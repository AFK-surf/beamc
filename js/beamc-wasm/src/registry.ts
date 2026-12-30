// Maps `{host, Name}` port names to drivers. A name is exact, or a prefix when it ends
// with `*`. An exact name wins over prefixes, and the longest prefix wins among those.

export interface NamedDriver {
  readonly names: readonly string[];
}

export class DriverRegistry<D extends NamedDriver> {
  readonly #exact = new Map<string, D>();
  readonly #prefixes = new Map<string, D>();
  #ordered: Array<[string, D]> = [];

  add(driver: D): { dispose(): void } {
    const names = driver.names;
    if (!Array.isArray(names) || names.length === 0) {
      throw new TypeError('a host driver needs a nonempty names array');
    }
    const exact: string[] = [];
    const prefixes: string[] = [];
    for (const name of names) {
      if (typeof name !== 'string' || name.length === 0) {
        throw new TypeError('host driver names are nonempty strings');
      }
      const star = name.indexOf('*');
      if (star !== -1 && star !== name.length - 1) {
        throw new TypeError(`'*' may only end a host driver name: ${name}`);
      }
      const [list, table, key] = star === -1
        ? [exact, this.#exact, name]
        : [prefixes, this.#prefixes, name.slice(0, -1)];
      if (table.has(key) || list.includes(key)) {
        throw new Error(`a host driver is already registered for ${name}`);
      }
      list.push(key);
    }
    for (const name of exact) this.#exact.set(name, driver);
    for (const prefix of prefixes) this.#prefixes.set(prefix, driver);
    this.#reorder();
    let registered = true;
    return {
      dispose: () => {
        if (!registered) return;
        registered = false;
        for (const name of exact) this.#exact.delete(name);
        for (const prefix of prefixes) this.#prefixes.delete(prefix);
        this.#reorder();
      },
    };
  }

  find(name: string): D | undefined {
    const exact = this.#exact.get(name);
    if (exact) return exact;
    for (const [prefix, driver] of this.#ordered) {
      if (name.startsWith(prefix)) return driver;
    }
    return undefined;
  }

  #reorder(): void {
    this.#ordered = [...this.#prefixes].sort(([a], [b]) => b.length - a.length);
  }
}
