Renderable Quantitative Systems Language (RQSL) is an experimental compiled programming language with numerical reproducibility as a primary focus.

RQSL is intended to be used alongside its [editor] (https://github.com/Lolcarrots/RQSL-Editor) to render its LaTeX-like syntax.

RQSL was designed to be deterministic, and its multithreading functionality acts as a total "budget" that allows threads to join in only when tasks don't need to be performed sequentially. RQSL enforces IEEE binary64 for floating point operations (no fast-math or mixed CPU precision), but the handling differs from IEEE 754 in subtle ways (namely an invalid action like dividing by 0 in RQSL gives an error). RQSL also rounds to nearest and to evens on ties, rounds only once when floats and integers mix, and compares integers and floats exactly. All integers are exact in RQSL.

## Requirements
	Linux on x86-64
	Nim 2.2.4 (testing was conducted using this version)
	SWI-Prolog 9.0.4 (testing was conducted using this version)
	bash, gcc, and binutils

## Install
	bash runtime/build.sh

## Use
	runtime/bin/rqsl program.rqsl

The thread budget can be set with `THREADS=8 runtime/bin/rqsl program.rqsl` (default of 1 thread).
The first compile at each thread count takes a little bit, but subsequent runs are faster.

Keep `prolog/` and `runtime/` alongside each other.
