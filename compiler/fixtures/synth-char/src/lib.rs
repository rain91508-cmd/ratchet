//! Char storage in a synth component: macro synth scan (and the
//! driver resolved-type walk behind it) must reject by name —
//! char is not a hardware type (SV P0 subset).
use ratchet::{cl_component, cl_impl, Next};

pub type TagNext = Next<char>;

#[cl_component(synth)]
pub struct Comp {
    #[state(default = 'a')]
    pub tag: char,
    #[next]
    pub tag_next: Next<char>,
}
impl Comp {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}
#[cl_impl]
impl Comp {
    #[once]
    pub fn up(&mut self) {
        self.tag_next.set(self.tag);
    }
}
