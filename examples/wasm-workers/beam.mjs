// The host side of guest.erl, shared by the Durable Object (worker.mjs) and the Node test.
// guest.erl opens one "example" port and speaks this protocol:
//   guest -> host  <<0, Greeting>> at start, <<2, Payload>> per <<1, Payload>>,
//                  <<4>> 10 ms after the host's <<3>>, <<5>> per empty packet
//   host -> guest  <<1, Payload>>, <<3>> acknowledges a <<2>>, <<>>, <<6>> closes the port
// It is a host driver: the reactor routes the guest's {host, "example"} port to it.

export function exampleDriver() {
  const waiting = [];
  const driver = {
    names: ['example'],
    // Every packet is handled at once and nothing is held: no data ops for the reactor to charge.
    dataOps: [],
    port: undefined,
    greeting: undefined,
    closed: undefined,
    open(port) {
      driver.port = port;
    },
    command(port, packet) {
      if (packet[0] === 0) driver.greeting = new TextDecoder().decode(packet.subarray(1));
      // Acknowledge an accepted payload: the guest answers 10 ms later.
      if (packet[0] === 2) port.deliver(Uint8Array.of(3));
      const at = waiting.findIndex(([op]) => op === undefined || op === packet[0]);
      if (at !== -1) waiting.splice(at, 1)[0][1](packet);
    },
    closed(_port, cause) {
      driver.closed = cause;
    },
    /** Resolves with the next guest packet, or the next one whose first byte is `op`. */
    next(op) {
      return new Promise(resolve => waiting.push([op, resolve]));
    },
  };
  return driver;
}
