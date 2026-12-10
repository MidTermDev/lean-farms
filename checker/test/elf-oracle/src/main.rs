use sha2::{Digest, Sha256};
use solana_sbpf::{elf::Executable, program::{BuiltinProgram, SBPFVersion}, vm::{Config, ContextObject}};
use std::sync::Arc;

struct Ctx;
impl ContextObject for Ctx {
    fn consume(&mut self, _amount: u64) {}
    fn get_remaining(&self) -> u64 { 0 }
    fn active_mapping_ptr(&mut self) -> std::ptr::NonNull<solana_sbpf::memory_region::MemoryMapping> { unreachable!() }
}
fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{:02x}", x)).collect() }
fn sha(b: &[u8]) -> String { hex(&Sha256::digest(b)) }

fn main() {
    // the loader as a cluster that runs sBPF v3 programs has it, with only v3 enabled
    let config = Config { enabled_sbpf_versions: SBPFVersion::V3..=SBPFVersion::V3, ..Config::default() };
    let loader = Arc::new(BuiltinProgram::<Ctx>::new_loader(config));
    for f in std::env::args().skip(1) {
        let bytes = std::fs::read(&f).expect("read");
        match Executable::<Ctx>::load(&bytes, loader.clone()) {
            Ok(e) => {
                let (_vaddr, text) = e.get_text_bytes();
                let ro = e.get_ro_section();
                println!("{{\"sha256\":\"{}\",\"ok\":true,\"text\":\"{}\",\"text_len\":{},\"ro\":\"{}\",\"ro_len\":{},\"entry\":{}}}",
                    sha(&bytes), sha(text), text.len(), sha(ro), ro.len(), e.get_entrypoint_instruction_offset());
            }
            Err(err) => println!("{{\"sha256\":\"{}\",\"ok\":false,\"reason\":\"{}\"}}", sha(&bytes), format!("{:?}", err).replace('"', "'")),
        }
    }
}
