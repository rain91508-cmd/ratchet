// Included between the prim sources and tc_sram.sv in run.sh's
// single-unit read_slang invocation: prim_ram_1p needs SYNTHESIS
// defined (dummy assert macros, no DPI memload), while tc_sram
// needs it undefined to elaborate its functional model instead
// of the synthesis blackbox.
`undef SYNTHESIS
`undef TARGET_SYNTHESIS
