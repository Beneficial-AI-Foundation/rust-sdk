#![allow(dead_code)]
pub mod model {
    pub type JsonObject = serde_json::Map<String, serde_json::Value>;
}
pub mod transport;
#[cfg(test)]
mod diff;
