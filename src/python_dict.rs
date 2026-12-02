//! Python's insertion-ordered dictionaries, as far as the verifiers need them for their records:
//! a counter that keeps its keys in the order of first use (`collections.Counter`), and a map
//! from text keys to any serializable value. Both are written to JSON in that order.
//! (`serde_json`'s own maps sort their keys in this crate.)

use serde::ser::SerializeMap;
use serde::{Serialize, Serializer};

/// A map that keeps its keys in the order of first insertion.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OrderedMap<V>(Vec<(String, V)>);

impl<V> Default for OrderedMap<V> {
    fn default() -> OrderedMap<V> {
        OrderedMap(Vec::new())
    }
}

impl<V> OrderedMap<V> {
    pub fn new() -> OrderedMap<V> {
        OrderedMap::default()
    }

    /// `d[key] = value`: replaces the value of an existing key in place, or appends a new key.
    pub fn insert(&mut self, key: &str, value: V) {
        match self.0.iter_mut().find(|(k, _)| k == key) {
            Some(entry) => entry.1 = value,
            None => self.0.push((key.to_owned(), value)),
        }
    }

    pub fn get(&self, key: &str) -> Option<&V> {
        self.0.iter().find(|(k, _)| k == key).map(|(_, v)| v)
    }

    pub fn get_mut(&mut self, key: &str) -> Option<&mut V> {
        self.0.iter_mut().find(|(k, _)| k == key).map(|(_, v)| v)
    }

    pub fn contains_key(&self, key: &str) -> bool {
        self.get(key).is_some()
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// The entries in insertion order.
    pub fn iter(&self) -> impl Iterator<Item = (&str, &V)> {
        self.0.iter().map(|(k, v)| (k.as_str(), v))
    }

    pub fn keys(&self) -> impl Iterator<Item = &str> {
        self.0.iter().map(|(k, _)| k.as_str())
    }

    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.0.iter().map(|(_, v)| v)
    }
}

impl<V: Serialize> Serialize for OrderedMap<V> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (key, value) in &self.0 {
            map.serialize_entry(key, value)?;
        }
        map.end()
    }
}

/// `collections.Counter` with text keys and counts that are not negative.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Counter(OrderedMap<u64>);

impl Counter {
    pub fn new() -> Counter {
        Counter::default()
    }

    /// `counter[key] += amount`. Panics if the count would exceed 64 bits.
    pub fn add(&mut self, key: &str, amount: u64) {
        let current = self.get(key);
        self.0.insert(key, current.checked_add(amount).expect("a count that fits in 64 bits"));
    }

    /// `counter[key] = value`.
    pub fn set(&mut self, key: &str, value: u64) {
        self.0.insert(key, value);
    }

    /// `counter[key]`, which is zero for a key that was never used (and does not add the key).
    pub fn get(&self, key: &str) -> u64 {
        self.0.get(key).copied().unwrap_or(0)
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// The entries in order of first use.
    pub fn iter(&self) -> impl Iterator<Item = (&str, u64)> {
        self.0.iter().map(|(k, v)| (k, *v))
    }
}

impl Serialize for Counter {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.0.serialize(serializer)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_counter_is_written_in_order_of_first_use() {
        let mut counts = Counter::new();
        counts.add("zebra", 2);
        counts.add("apple", 1);
        counts.add("zebra", 3);
        counts.set("mango", 7);
        assert_eq!(serde_json::to_string(&counts).unwrap(), r#"{"zebra":5,"apple":1,"mango":7}"#);
        assert_eq!((counts.get("zebra"), counts.get("missing"), counts.len()), (5, 0, 3));
    }

    #[test]
    fn a_map_replaces_in_place_and_appends_new_keys() {
        let mut map = OrderedMap::new();
        map.insert("b", vec![1]);
        map.insert("a", vec![2]);
        map.insert("b", vec![3, 4]);
        assert_eq!(serde_json::to_string(&map).unwrap(), r#"{"b":[3,4],"a":[2]}"#);
        assert_eq!(map.keys().collect::<Vec<_>>(), ["b", "a"]);
    }
}
