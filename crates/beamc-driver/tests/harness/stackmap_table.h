/* Independent reader for the stack map wire records in beamc_core::abi_names::tables. */
#ifndef BEAMC_TEST_STACKMAP_TABLE_H
#define BEAMC_TEST_STACKMAP_TABLE_H

#define TEST_STACK_MAP_PAGED (UINT32_C(1) << 31)
#define TEST_STACK_MAP_PAGE_BITS 12
#define TEST_STACK_MAP_DESCRIPTOR_BITS (32 - TEST_STACK_MAP_PAGE_BITS)
#define TEST_STACK_MAP_ROOT_BYTES 4

typedef struct {
    const uint8_t *pages;
    const uint8_t *rows;
    const uint8_t *descriptors;
    const uint8_t *roots;
    uint32_t row_count;
    uint32_t page_count;
} TestStackMaps;

static TestStackMaps test_stack_maps(const uint8_t *table) {
    uint32_t row_count = rd32(table);
    if (!(rd32(table + 4) & TEST_STACK_MAP_PAGED)) {
        const uint8_t *rows = table + 8;
        return (TestStackMaps){NULL, rows, NULL, rows + 16 * (size_t)row_count, row_count, 0};
    }
    uint32_t page_count = rd32(table + 8);
    uint32_t descriptor_count = rd32(table + 12);
    const uint8_t *pages = table + 16;
    const uint8_t *rows = pages + 4 * ((size_t)page_count + 1);
    const uint8_t *descriptors = rows + 4 * (size_t)row_count;
    return (TestStackMaps){pages, rows, descriptors, descriptors + 8 * (size_t)descriptor_count,
                           row_count, page_count};
}

static uint32_t test_stack_map_key(TestStackMaps maps, uint32_t row) {
    if (!maps.pages) return rd32(maps.rows + 16 * (size_t)row);
    return rd32(maps.rows + 4 * (size_t)row) >> TEST_STACK_MAP_DESCRIPTOR_BITS;
}

/* Empty root lists are valid. NULL means the table has no row at the exact PC. */
static const uint8_t *test_stack_map_roots(TestStackMaps maps, uint32_t pc, uint16_t *count) {
    uint32_t lo = 0, hi = maps.row_count;
    if (maps.pages) {
        uint32_t page = pc >> TEST_STACK_MAP_PAGE_BITS;
        if (page >= maps.page_count) return NULL;
        lo = rd32(maps.pages + 4 * (size_t)page);
        hi = rd32(maps.pages + 4 * ((size_t)page + 1));
        pc &= (UINT32_C(1) << TEST_STACK_MAP_PAGE_BITS) - 1;
    }
    uint32_t end = hi;
    while (lo < hi) {
        uint32_t mid = lo + (hi - lo) / 2;
        if (test_stack_map_key(maps, mid) < pc) lo = mid + 1; else hi = mid;
    }
    if (lo == end || test_stack_map_key(maps, lo) != pc) return NULL;

    uint32_t first;
    if (maps.pages) {
        uint32_t descriptor = rd32(maps.rows + 4 * (size_t)lo)
                            & ((UINT32_C(1) << TEST_STACK_MAP_DESCRIPTOR_BITS) - 1);
        const uint8_t *entry = maps.descriptors + 8 * (size_t)descriptor;
        first = rd32(entry);
        *count = rd16(entry + 6);
    } else {
        const uint8_t *entry = maps.rows + 16 * (size_t)lo;
        first = rd32(entry + 8);
        *count = rd16(entry + 6);
    }
    return maps.roots + TEST_STACK_MAP_ROOT_BYTES * (size_t)first;
}

static inline int test_stack_maps_sorted(TestStackMaps maps) {
    uint32_t page_count = maps.pages ? maps.page_count : 1;
    uint32_t start = 0;
    if (maps.pages && rd32(maps.pages) != 0) return 0;
    for (uint32_t page = 0; page < page_count; page++) {
        uint32_t end = maps.pages ? rd32(maps.pages + 4 * ((size_t)page + 1)) : maps.row_count;
        if (end < start || end > maps.row_count) return 0;
        for (uint32_t row = start; row < end; row++) {
            if (row != start && test_stack_map_key(maps, row - 1) >= test_stack_map_key(maps, row)) return 0;
        }
        start = end;
    }
    return start == maps.row_count;
}

#endif
