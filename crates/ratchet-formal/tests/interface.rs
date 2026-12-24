//! API/impl formal encoding (§3): a contract-typed caller encodes
//! as Caller<Arg, Ret> resolved from the interface declaration;
//! the bound is the elaboration-checked assume/guarantee boundary.

use ratchet_formal::{encode, EncodeConfig};

const SRC: &str = r#"
use ratchet::{cl_component, cl_impl, cl_interface, ContractCaller, Next, Pending};

#[cl_interface]
pub trait PutIfc {
    #[callee(vis = bypass, sets = 1, calls = 0)]
    fn put(&mut self, v: u64);
}

#[cl_component]
pub struct ProdCL {
    #[caller]
    pub out: ContractCaller<PutIfcPut>,
    #[state(default = 0)]
    pub n: u64,
    #[next]
    pub n_next: Next<u64>,
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
}
impl ProdCL {
    pub fn construct() -> Self { Self::cl_new() }
}
#[cl_impl]
impl ProdCL {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) { self.req.set(v); }
    #[once]
    pub fn up(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            if self.out.try_call(v).is_some() {
                self.n_next.set(self.n + 1);
            }
        }
    }
}
"#;

#[test]
fn contract_caller_encodes_as_caller() {
    let cfg = EncodeConfig::new("ProdCL");
    let enc = encode(&[SRC], &cfg).expect("encode ProdCL with contract caller");
    assert!(
        enc.ts.state.iter().any(|v| v.name.contains("n")),
        "state present: {:?}",
        enc.ts.state.iter().map(|v| &v.name).collect::<Vec<_>>()
    );
}

#[test]
fn missing_interface_is_named_refusal() {
    let src = SRC.replace(
        "#[cl_interface]\npub trait PutIfc {\n    #[callee(vis = bypass, sets = 1, calls = 0)]\n    fn put(&mut self, v: u64);\n}",
        "",
    );
    let cfg = EncodeConfig::new("ProdCL");
    match encode(&[&src], &cfg) {
        Ok(_) => panic!("must refuse without interface declaration"),
        Err(e) => assert!(e.to_string().contains("cl_interface"), "{e}"),
    }
}
