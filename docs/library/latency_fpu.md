# Latency FPU example (`latency_fpu`)

`FpuLatencyCL`: `div` pipelined latency 10, `sqrt` multicycle
latency 20, declared with `#[latency(N, pipelined|multicycle)]`
on pure compute functions. E-class ready (registered queue
state, response held until consumed). CL simulation is
cycle-exact via tick-boundary advance; SV emission rewrites
to queue/countdown registers with accept/resp port groups.
Float compute is non-synth: div 10 pipelined / sqrt 20
multicycle matches no stdlib unit contract (FpDivSqrtCL is
f32 28 / f64 57 multicycle, substituted through the
autosynth registry on exact match), so SV refuses by
default and emits a NON-SYNTHESIZABLE simulation model
(same cycle contract/function, real arithmetic at accept,
packed 64-bit f64 ports/storage) only under
`EmitConfig::latency_sim_model(true)`. Formal
encoding is a named exclusion. See SPEC §3 latency.
