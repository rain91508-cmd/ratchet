#!/usr/bin/env python3
"""Generate structural SV miters mirroring csa_prefix.rs.

The stage loops below transcribe the Rust pure helpers
loop-for-loop (same spans, same snapshot semantics), so the
SAT check proves the network structure against behavioral
addition. The Rust side is pinned to the same identities by
the exhaustive/randomized goldens in tests/csa_prefix.rs.
Regenerate with: python3 gen_miter.py > miter.sv
"""

import sys


def prefix_module(name, n, network):
    lines = []
    lines.append(f"module {name} (")
    lines.append(f"    input wire [{n-1}:0] a,")
    lines.append(f"    input wire [{n-1}:0] b,")
    lines.append("    input wire cin,")
    lines.append(f"    output wire [{n-1}:0] sum,")
    lines.append("    output wire cout")
    lines.append(");")
    # Leaf stage 0.
    for i in range(n):
        lines.append(f"    wire g_0_{i} = a[{i}] & b[{i}];")
        lines.append(f"    wire p_0_{i} = a[{i}] ^ b[{i}];")
    stage = 0

    def combine_stage(cells):
        """cells: list of (i, lo) combined this stage."""
        nonlocal stage
        prev = stage
        stage += 1
        combined = {i: lo for i, lo in cells}
        for i in range(n):
            if i in combined:
                lo = combined[i]
                lines.append(
                    f"    wire g_{stage}_{i} = g_{prev}_{i} | (p_{prev}_{i} & g_{prev}_{lo});"
                )
                lines.append(f"    wire p_{stage}_{i} = p_{prev}_{i} & p_{prev}_{lo};")
            else:
                lines.append(f"    wire g_{stage}_{i} = g_{prev}_{i};")
                lines.append(f"    wire p_{stage}_{i} = p_{prev}_{i};")

    if network == "ks":
        span = 1
        while span < n:
            combine_stage([(i, i - span) for i in range(span, n)])
            span *= 2
    elif network == "sklansky":
        span = 1
        while span < n:
            cells = []
            base = 0
            while base < n:
                mid = base + span - 1
                if mid < n:
                    i = base + span
                    while i < n and i < base + 2 * span:
                        cells.append((i, mid))
                        i += 1
                base += 2 * span
            combine_stage(cells)
            span *= 2
    elif network == "bk":
        span = 1
        while span < n:
            cells = []
            i = 2 * span - 1
            while i < n:
                cells.append((i, i - span))
                i += 2 * span
            combine_stage(cells)
            span *= 2
        span //= 4
        while span >= 1:
            cells = []
            i = 3 * span - 1
            while i < n:
                cells.append((i, i - span))
                i += 2 * span
            combine_stage(cells)
            if span == 1:
                break
            span //= 2
    elif network == "hc":
        combine_stage([(i, i - 1) for i in range(1, n, 2)])
        span = 2
        while span < n:
            combine_stage([(i, i - span) for i in range(1, n, 2) if i >= span])
            span *= 2
        combine_stage([(i, i - 1) for i in range(2, n, 2)])
    else:
        raise ValueError(network)

    for i in range(n):
        if i == 0:
            lines.append(f"    assign sum[{i}] = p_0_{i} ^ cin;")
        else:
            lines.append(
                f"    assign sum[{i}] = p_0_{i} ^ (g_{stage}_{i-1} | (p_{stage}_{i-1} & cin));"
            )
    lines.append(f"    assign cout = g_{stage}_{n-1} | (p_{stage}_{n-1} & cin);")
    lines.append("endmodule")
    lines.append("")
    return lines


def dadda_target(k):
    if k <= 2:
        return k
    d = 2
    while True:
        nxt = d + d // 2
        if nxt >= k:
            return d
        d = nxt


def csa_module(name, n, k, r, schedule):
    lines = []
    lines.append(f"module {name} (")
    for j in range(k):
        lines.append(f"    input wire [{n-1}:0] op{j},")
    lines.append(f"    output wire [{r-1}:0] sum,")
    lines.append(f"    output wire [{r-1}:0] carry")
    lines.append(");")
    rows = []
    for j in range(k):
        lines.append(f"    wire [{r-1}:0] row_0_{j} = {{{r-n}'b0, op{j}}};")
        rows.append(f"row_0_{j}")
    stage = 0
    count = k
    while count > 2:
        triples = count - dadda_target(count) if schedule == "dadda" else count // 3
        stage += 1
        nxt = []
        out = 0
        for t in range(triples):
            x, y, z = rows[3 * t], rows[3 * t + 1], rows[3 * t + 2]
            lines.append(f"    wire [{r-1}:0] row_{stage}_{out} = {x} ^ {y} ^ {z};")
            lines.append(
                f"    wire [{r-1}:0] row_{stage}_{out+1} = "
                f"(({x} & {y}) | ({x} & {z}) | ({y} & {z})) << 1;"
            )
            nxt += [f"row_{stage}_{out}", f"row_{stage}_{out+1}"]
            out += 2
        for j in range(3 * triples, count):
            lines.append(f"    wire [{r-1}:0] row_{stage}_{out} = {rows[j]};")
            nxt.append(f"row_{stage}_{out}")
            out += 1
        rows = nxt
        count = out
    lines.append(f"    assign sum = {rows[0]};")
    lines.append(f"    assign carry = {rows[1]};")
    lines.append("endmodule")
    lines.append("")
    return lines


def compress42_module(name, n):
    lines = [f"module {name} ("]
    for port in "abcd":
        lines.append(f"    input wire [{n-1}:0] {port},")
    lines.append("    input wire cin,")
    lines.append(f"    output wire [{n-1}:0] sum,")
    lines.append(f"    output wire [{n-1}:0] carry,")
    lines.append(f"    output wire [{n-1}:0] cout")
    lines.append(");")
    lines.append("    wire chained_0 = cin;")
    for i in range(n):
        lines.append(f"    wire partial_{i} = a[{i}] ^ b[{i}] ^ c[{i}];")
        lines.append(
            f"    wire cout_{i} = (a[{i}] & b[{i}]) | (a[{i}] & c[{i}]) | (b[{i}] & c[{i}]);"
        )
        lines.append(f"    assign sum[{i}] = partial_{i} ^ d[{i}] ^ chained_{i};")
        lines.append(
            f"    assign carry[{i}] = (partial_{i} & d[{i}]) | "
            f"(partial_{i} & chained_{i}) | (d[{i}] & chained_{i});"
        )
        lines.append(f"    assign cout[{i}] = cout_{i};")
        if i + 1 < n:
            lines.append(f"    wire chained_{i+1} = cout_{i};")
    lines.append("endmodule")
    lines.append("")
    return lines


def main():
    out = []
    out.append("// Structural formal miters for ratchet_stdlib::csa_prefix.")
    out.append("// GENERATED by gen_miter.py — do not edit by hand.")
    out.append("// Each DUT transcribes the Rust stage loops; each miter")
    out.append("// asserts equality with behavioral addition. Judge:")
    out.append("// yosys sat -prove-asserts (see run.sh).")
    out.append("")
    out.append("`default_nettype none")
    out.append("")

    tops = []
    # Prefix adders: 64-bit (power of two) and 37-bit
    # (non-power-of-two edge structure), all four networks.
    for n in (64, 37):
        for net, label in [
            ("ks", "kogge_stone"),
            ("bk", "brent_kung"),
            ("hc", "han_carlson"),
            ("sklansky", "sklansky"),
        ]:
            dut = f"prefix_{label}_{n}"
            out += prefix_module(dut, n, net)
            top = f"miter_{dut}"
            tops.append(top)
            out += [
                f"module {top} (input wire [{n-1}:0] a, input wire [{n-1}:0] b,",
                "    input wire cin);",
                f"    wire [{n-1}:0] sum;",
                "    wire cout;",
                f"    {dut} dut (.a(a), .b(b), .cin(cin), .sum(sum), .cout(cout));",
                f"    wire [{n}:0] expected = {{1'b0, a}} + {{1'b0, b}} + cin;",
                f"    always @* assert ({{cout, sum}} == expected);",
                "endmodule",
                "",
            ]

    # CSA trees, both schedules, multi-stage. Sizes are
    # bounded by SAT hardness of multi-operand-sum
    # equivalence (K=8/N=16 and K=13/N=8 did not finish
    # under yosys/minisat in minutes); the Rust goldens
    # cover larger K/N randomized and exhaustive-small.
    for schedule, k, n, r in [
        ("wallace", 6, 16, 19),
        ("dadda", 6, 8, 11),
        ("wallace", 5, 8, 11),
        ("dadda", 9, 4, 8),
    ]:
        dut = f"csa_{schedule}_k{k}_n{n}"
        out += csa_module(dut, n, k, r, schedule)
        top = f"miter_{dut}"
        tops.append(top)
        ports = ", ".join(f"input wire [{n-1}:0] op{j}" for j in range(k))
        conns = ", ".join(f".op{j}(op{j})" for j in range(k))
        total = " + ".join(f"{{{{{r-n}'b0, op{j}}}}}" for j in range(k))
        out += [
            f"module {top} ({ports});",
            f"    wire [{r-1}:0] sum;",
            f"    wire [{r-1}:0] carry;",
            f"    {dut} dut ({conns}, .sum(sum), .carry(carry));",
            f"    wire [{r-1}:0] expected = {total};",
            "    always @* assert (sum + carry == expected);",
            "endmodule",
            "",
        ]

    # 4:2 compressor N=16: value identity + cout
    # independence of cin (two instances).
    n = 16
    out += compress42_module("compress_4_2_16", n)
    top = "miter_compress_4_2_16"
    tops.append(top)
    out += [
        f"module {top} (input wire [{n-1}:0] a, input wire [{n-1}:0] b,",
        f"    input wire [{n-1}:0] c, input wire [{n-1}:0] d, input wire cin);",
        f"    wire [{n-1}:0] sum, carry, cout, sum0, carry0, cout0;",
        "    compress_4_2_16 dut (.a(a), .b(b), .c(c), .d(d), .cin(cin),",
        "        .sum(sum), .carry(carry), .cout(cout));",
        "    compress_4_2_16 dut0 (.a(a), .b(b), .c(c), .d(d), .cin(1'b0),",
        "        .sum(sum0), .carry(carry0), .cout(cout0));",
        f"    wire [{n+1}:0] expected = a + b + c + d + cin;",
        f"    wire [{n+1}:0] actual = sum + (carry << 1) + (cout[{n-1}] << {n});",
        "    always @* assert (actual == expected);",
        "    always @* assert (cout == cout0);",
        "endmodule",
        "",
    ]

    out.append("`default_nettype wire")
    sys.stdout.write("\n".join(out))
    sys.stderr.write("tops: " + " ".join(tops) + "\n")


if __name__ == "__main__":
    main()
