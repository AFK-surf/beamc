// Go baseline kernels for beamc-bench. Each kernel mirrors erl/beamc_bench.erl
// operation for operation and prints one JSON line with a checksum so the runner
// can verify the implementations are equivalent.
//
// Usage: gobench <kernel> <repeats>
package main

import (
	"encoding/binary"
	"fmt"
	"os"
	"runtime"
	"sort"
	"strconv"
	"sync"
	"time"
)

func fib(n int) int {
	if n < 2 {
		return n
	}
	return fib(n-1) + fib(n-2)
}

func sumLoop(n int) int {
	acc := 0
	for ; n > 0; n-- {
		acc += n
	}
	return acc
}

// makeBin builds the same deterministic 64 MiB pattern as the Erlang kernel.
func makeBin(size int) []byte {
	pat := make([]byte, 256)
	for i := range pat {
		pat[i] = byte((i*31 + 7) & 255)
	}
	b := make([]byte, size)
	for off := 0; off < size; off += len(pat) {
		copy(b[off:], pat)
	}
	return b
}

func binU32Sum(b []byte) uint64 {
	var acc uint64
	for i := 0; i+4 <= len(b); i += 4 {
		acc += uint64(binary.LittleEndian.Uint32(b[i:]))
	}
	return acc
}

type point struct{ x, y int }

type okPoint struct {
	ok bool
	p  point
}

//go:noinline
func mkPoint(n int) okPoint { return okPoint{true, point{n, n * 3}} }

func moveP(r okPoint) okPoint {
	if !r.ok {
		return r
	}
	return okPoint{true, point{r.p.x + 1, r.p.y - 1}}
}

func tuplePipeline(n int) int {
	acc := 0
	for ; n > 0; n-- {
		r := moveP(mkPoint(n))
		if r.ok {
			acc += r.p.x*2 + r.p.y
		}
	}
	return acc
}

// ring: n goroutines connected by unbuffered channels pass a token around hops+1 times.
func ring(n, hops int) int {
	first := make(chan int)
	in := first
	for i := 1; i < n; i++ {
		out := make(chan int)
		go func(in, out chan int) {
			for v := range in {
				out <- v
			}
			close(out)
		}(in, out)
		in = out
	}
	last := in
	first <- hops
	for {
		v := <-last
		if v == 0 {
			close(first)
			for range last {
			}
			return n
		}
		first <- v - 1
	}
}

func percentile(sorted []float64, p float64) float64 {
	if len(sorted) == 0 {
		return 0
	}
	return sorted[int(float64(len(sorted)-1)*p)]
}

// preempt measures, while every core runs a CPU-bound goroutine:
//  1. lateness of a 1 ms timer sleep,
//  2. one-way channel message latency (sender timestamps, blocked receiver measures),
//  3. ping-pong round trip time.
func preempt(samples int) (wake, oneway, rtt []float64) {
	stop := make(chan struct{})
	var wg sync.WaitGroup
	sink := make([]int, runtime.GOMAXPROCS(0))
	for c := 0; c < runtime.GOMAXPROCS(0); c++ {
		wg.Add(1)
		go func(c int) {
			defer wg.Done()
			x := 0
			for {
				for i := 0; i < 1<<16; i++ {
					x += i ^ c
				}
				select {
				case <-stop:
					sink[c] = x
					return
				default:
				}
			}
		}(c)
	}
	time.Sleep(50 * time.Millisecond)
	for i := 0; i < samples; i++ {
		t0 := time.Now()
		time.Sleep(time.Millisecond)
		wake = append(wake, float64(time.Since(t0).Nanoseconds()-1_000_000)/1000.0)
	}
	msgs := make(chan time.Time)
	go func() {
		for i := 0; i < samples; i++ {
			msgs <- time.Now()
			time.Sleep(time.Millisecond)
		}
	}()
	for i := 0; i < samples; i++ {
		t := <-msgs
		oneway = append(oneway, float64(time.Since(t).Nanoseconds())/1000.0)
	}
	ping, pong := make(chan int), make(chan int)
	go func() {
		for v := range ping {
			pong <- v
		}
	}()
	for i := 0; i < samples; i++ {
		t0 := time.Now()
		ping <- i
		<-pong
		rtt = append(rtt, float64(time.Since(t0).Nanoseconds())/1000.0)
		time.Sleep(200 * time.Microsecond)
	}
	close(ping)
	close(stop)
	wg.Wait()
	sort.Float64s(wake)
	sort.Float64s(oneway)
	sort.Float64s(rtt)
	return
}

func lat(name string, l []float64) string {
	return fmt.Sprintf("\"%s_p50_us\":%.1f,\"%s_p95_us\":%.1f,\"%s_p99_us\":%.1f,\"%s_max_us\":%.1f",
		name, percentile(l, .5), name, percentile(l, .95), name, percentile(l, .99), name, l[len(l)-1])
}

func median(ns []int64) int64 {
	s := append([]int64(nil), ns...)
	sort.Slice(s, func(i, j int) bool { return s[i] < s[j] })
	return s[len(s)/2]
}

func timeIt(repeats int, f func() string) (int64, string) {
	var times []int64
	var res string
	f() // warm-up
	for r := 0; r < repeats; r++ {
		t0 := time.Now()
		res = f()
		times = append(times, time.Since(t0).Nanoseconds())
	}
	return median(times), res
}

func main() {
	if len(os.Args) < 3 {
		fmt.Fprintln(os.Stderr, "usage: gobench <kernel> <repeats>")
		os.Exit(2)
	}
	k := os.Args[1]
	repeats, _ := strconv.Atoi(os.Args[2])
	switch k {
	case "fib":
		ns, r := timeIt(repeats, func() string { return strconv.Itoa(fib(38)) })
		fmt.Printf("{\"bench\":\"fib\",\"ops\":1,\"median_ns\":%d,\"result\":\"%s\"}\n", ns, r)
	case "sum_loop":
		n := 100_000_000
		ns, r := timeIt(repeats, func() string { return strconv.Itoa(sumLoop(n)) })
		fmt.Printf("{\"bench\":\"sum_loop\",\"ops\":%d,\"median_ns\":%d,\"result\":\"%s\"}\n", n, ns, r)
	case "bin_u32_sum":
		b := makeBin(64 << 20)
		ns, r := timeIt(repeats, func() string { return strconv.FormatUint(binU32Sum(b), 10) })
		fmt.Printf("{\"bench\":\"bin_u32_sum\",\"ops\":%d,\"bytes\":%d,\"median_ns\":%d,\"result\":\"%s\"}\n", len(b)/4, len(b), ns, r)
	case "tuple_record_pipeline":
		n := 10_000_000
		ns, r := timeIt(repeats, func() string { return strconv.Itoa(tuplePipeline(n)) })
		fmt.Printf("{\"bench\":\"tuple_record_pipeline\",\"ops\":%d,\"median_ns\":%d,\"result\":\"%s\"}\n", n, ns, r)
	case "ring_100k":
		n, hops := 100_000, 10
		ns, r := timeIt(repeats, func() string { return strconv.Itoa(ring(n, hops)) })
		fmt.Printf("{\"bench\":\"ring_100k\",\"ops\":%d,\"median_ns\":%d,\"result\":\"%s\"}\n", n*(hops+1), ns, r)
	case "p99_preempt_latency":
		wake, oneway, rtt := preempt(1000)
		fmt.Printf("{\"bench\":\"p99_preempt_latency\",\"cores\":%d,%s,%s,%s,\"result\":\"ok\"}\n",
			runtime.GOMAXPROCS(0), lat("wake", wake), lat("oneway", oneway), lat("rtt", rtt))
	default:
		fmt.Fprintln(os.Stderr, "unknown kernel", k)
		os.Exit(2)
	}
}
