# Latency FPU example (`latency_fpu`)

`FpuLatencyCL`: `div` pipelined latency 10, `sqrt` multicycle
latency 20, declared with `#[latency(N, pipelined|multicycle)]`
on pure compute functions. E-class ready (registered queue
state, response held until consumed). CL simulation is
cycle-exact via tick-boundary advance; SV emission rewrites
to queue/countdown registers with accept/resp port groups.
Float compute is non-synth: SV refuses the body by name
until an FP substitution source is supplied. Formal
encoding is a named exclusion. See SPEC §3 latency.
