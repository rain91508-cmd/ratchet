// Differential instantiation vehicle: CRC-32/ISO-HDLC and
// CRC-16/XMODEM processors.
#[cl_component]
pub struct CrcDiffTopCL {
    pub crc32: CompHandle<Crc32IsoHdlcCL>,
    pub crc16: CompHandle<Crc16XmodemCL>,
}

impl CrcDiffTopCL {
    pub fn construct(sim: &mut Sim) -> CompHandle<CrcDiffTopCL> {
        let crc32 = sim.add_named("crc32", Crc32IsoHdlcCL::construct());
        let crc16 = sim.add_named("crc16", Crc16XmodemCL::construct());
        sim.add_named("top", CrcDiffTopCL::cl_new(crc32, crc16))
    }
}

#[cl_impl]
impl CrcDiffTopCL {}
