//! Scalar peer indexes share one tree implementation across ports and
//! connection record types. A slot stays put until all its keys are gone.

pub(crate) type Key = (u64, u64);
// Keep tree operations out of each caller's record-type instantiation.
#[derive(Default, Debug)]
pub(crate) struct Index(std::collections::BTreeMap<Key, usize>);

impl Index {
    #[inline(never)]
    pub(crate) fn insert(&mut self, key: Key, slot: usize) {
        self.0.insert(key, slot);
    }

    #[inline(never)]
    pub(crate) fn remove(&mut self, key: &Key) -> Option<usize> {
        self.0.remove(key)
    }

    #[inline(never)]
    pub(crate) fn get(&self, key: &Key) -> Option<usize> {
        self.0.get(key).copied()
    }

    #[inline(never)]
    pub(crate) fn group(&self, owner: u64) -> impl Iterator<Item = (&Key, &usize)> {
        self.0.range((owner, 0)..=(owner, u64::MAX))
    }

    pub(crate) fn values(&self) -> impl Iterator<Item = &usize> {
        self.0.values()
    }

    pub(crate) fn len(&self) -> usize { self.0.len() }

    pub(crate) fn drain(self) -> impl Iterator<Item = (Key, usize)> {
        self.0.into_iter()
    }

    #[cfg(test)]
    pub(crate) fn is_empty(&self) -> bool { self.0.is_empty() }
}

#[derive(Debug)]
pub(crate) struct Records<T> {
    pub(crate) index: Index,
    slots: Vec<Option<T>>,
    free: Vec<usize>,
}

impl<T> Default for Records<T> {
    fn default() -> Self {
        Self { index: Index::default(), slots: Vec::new(), free: Vec::new() }
    }
}

impl<T> Records<T> {
    pub(crate) fn insert(&mut self, key: Key, value: T) -> usize {
        if let Some(slot) = self.index.get(&key) {
            self.slots[slot] = Some(value);
            return slot;
        }
        let slot = if let Some(slot) = self.free.pop() {
            self.slots[slot] = Some(value);
            slot
        } else {
            self.slots.push(Some(value));
            self.slots.len() - 1
        };
        self.index.insert(key, slot);
        slot
    }

    pub(crate) fn remove(&mut self, key: &Key) -> Option<T> {
        let slot = self.index.remove(key)?;
        self.free.push(slot);
        self.slots[slot].take()
    }

    pub(crate) fn at(&self, slot: usize) -> &T {
        self.slots[slot].as_ref().unwrap()
    }

    pub(crate) fn get_mut(&mut self, key: &Key) -> Option<&mut T> {
        self.slots[self.index.get(key)?].as_mut()
    }

    pub(crate) fn into_values(mut self) -> impl Iterator<Item = T> {
        self.index.drain().map(move |(_, slot)| self.slots[slot].take().unwrap())
    }

    pub(crate) fn storage_bytes(&self) -> usize {
        self.index.len() * size_of::<(Key, usize)>()
            + self.slots.capacity() * size_of::<Option<T>>()
            + self.free.capacity() * size_of::<usize>()
    }

    #[cfg(test)]
    pub(crate) fn len(&self) -> usize { self.index.len() }
}
