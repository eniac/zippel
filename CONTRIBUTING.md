# Contributing to Zippel

## Code layout

| Crate / directory | Description |
|---|---|
| [`lang`](lang) | Zippel language: parser, type checker, size concretization |
| [`graph`](graph) | Graph IR construction and prover/verifier projection |
| [`backend`](backend) | Concrete curve and field types backed by `arkworks` |
| [`analyses`](analyses) | Completeness and special-soundness analyses over Gröbner bases |
| [`runtime`](runtime) | Executes projected prover/verifier graphs on a work-stealing scheduler |
| [`share`](share) | Utilities shared across the workspace |
| [`fmt`](fmt) | `zippel-fmt`, the source formatter |
| [`check`](check) | `zippel-check`, which runs every compile-time check on `.zippel` files without a harness or inputs |
| [`experiments`](experiments) | Zippel vs. hand-optimized native baselines |
| [`examples`](examples) | Protocol implementations and their Rust harnesses |
| [`artifact`](artifact) | Docker image and scripts to reproduce our evaluation results |

## Development setup

Building the default workspace members only requires the nightly Rust toolchain
(see [README.md](README.md#quick-start)). Building or testing everything,
including the `experiments` crate (`cargo test-all`, or anything under `cargo
build --workspace`), also requires:

- `gcc`, `m4`, and `pkg-config` (the `arkworks`/GMP dependency chain)
- [Singular](https://www.singular.uni-kl.de/), the Gröbner-basis backend used by
  `analyses`' regression tests. Tests that need it are skipped with a warning if
  it is not on `PATH`.

## Before opening a pull request

CI runs these checks on every push to `main` and every pull request:

```bash
cargo fmt --all -- --check                # Rust formatting
cargo clippy --workspace --all-targets    # lints
cargo clippy -p experiments --all-targets --features dhat  # heap-profiling code
cargo zfmt --check examples/*/*.zippel    # Zippel formatting
RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps  # doc links
cargo test --workspace                    # tests (CI splits them across jobs)
cargo zrunr run <name> --size NAME=VALUE  # supply every declared size
```

Run them locally before submitting. CI builds the tests optimized
(`CARGO_PROFILE_TEST_OPT_LEVEL=3`, debug assertions still on) and passes
`--locked`, so commit `Cargo.lock` changes. To reformat in place instead of only
checking, drop `--check` from `cargo fmt`, or pass `--write` instead of
`--check` to `cargo zfmt`.

`cargo zfmt`, `cargo zcheck`, `cargo zrun`, and `cargo zrunr` are aliases
defined in [`.cargo/config.toml`](.cargo/config.toml) for `zippel-fmt`,
`zippel-check`, and the example runner (debug and release).

`cargo test` also runs `zippel-check` over every example
(`check/tests/examples.rs`) using automatic defaults. The checker searches for
small sizes that satisfy size/operator constraints and cover overloads in
function groups reachable from protocols. Unused helpers are still typechecked.
Pass `--size` to check specific sizes.

CI also fails if any path component (a directory or file name, ignoring
extension, case-insensitively) is a reserved Windows device name (`con`, `prn`,
`aux`, `nul`, `clock$`, `com1`-`com9`, `lpt1`-`lpt9`), since these cannot be
checked out on Windows.

## Benchmarking a pull request

Maintainers can compare a pull request's performance against its base by
commenting on the PR:

```text
/bench run
/bench analyze
```

`run` measures compilation, proving and verification at each example's run
defaults. `analyze` measures compilation, analysis preparation and every
analysis the example registers, at its analysis defaults. Without example names,
both use PST13, KZG and IPA. To benchmark other examples, list any registered in
`examples/registry.rs`:

```text
/bench run pst13 kzg
/bench analyze schnorr hyperplonk_zerocheck
```

Each revision decides which names it supports. A name that the base or head
does not register, or `analyze` on an example without analyses, shows as
`unsupported` for that side in the report. So a PR can benchmark an example it
adds, and a misspelled name shows up in the report rather than in a reply.

Two options change what is compared:

- `--size NAME=VALUE` (or `-s`) sets a size, as with `cargo zrun`. Repeat it for
  every size the examples declare; explicit sizes replace the defaults for all
  listed examples.
- `--base COMMIT` and `--head COMMIT` compare other commits. `COMMIT` is `main`,
  `pr`, or a SHA of at least seven characters from `main`, this PR, or its base
  branch.

For example:

```text
/bench run kzg --base abc1234 --head def5678
/bench run sumcheck --size NUM_VARS_CONST=4 --size MAX_DEGREE_CONST=2
```

The bot reacts with 👀 when it accepts a command, and replies with the reason
when it cannot. The report arrives as a PR comment, about ten minutes later for
the default `run`; each mode keeps one comment, which later requests update. A
new command cancels a running one of the same mode.

The report compares base and head for each phase, in executed instructions
(counted with Valgrind) and in wall time. Both sides run on the same machine,
and each phase is measured three times. A change marked "(noise)" lies within
the spread of those samples; a change outside it is in bold. Prefer the
instruction counts: wall time on shared CI machines is only a rough guide.

If the PR changes while a benchmark runs, the report says so instead of showing
numbers; comment again to measure the new code. Commits chosen with `--base` or
`--head` are always reported.

The benchmark builds and runs the PR's code, so only request it on code you
trust.

If you change the benchmark scripts in `.github/scripts/bench/`, run their
tests:

```sh
python3 -m unittest discover -s .github/scripts/bench/tests
```

## Creating a new protocol with Zippel

This walks through adding a new protocol end to end. As a running example, we
build `schnorr4`, a copy of [`examples/schnorr`](examples/schnorr) under a new
name.

### 1. Create the example directory

```bash
mkdir examples/schnorr4
```

Every example lives in its own `examples/<name>/` directory holding a
`<name>.zippel` protocol file and a `main.rs` harness.

### 2. Wire it into `examples/registry.rs`

Add a `#[path]` module declaration and an entry in the `with_examples!` list:

```rust
#[path = "schnorr4/main.rs"]
pub mod schnorr4;
```

```rust
macro_rules! with_examples {
    ($callback:ident) => {
        $callback! {
            // ...
            schnorr4,
            // ...
        }
    };
}
```

`with_examples!` registers each module's `spec()` under both `run` and
`analyze`, for `cargo zrun` and for [PR
benchmarks](#benchmarking-a-pull-request). Keep the list alphabetical. Examples
supply input construction and metadata; the common harness handles arguments,
compilation, timing and results.

### 3. Define the protocol

`examples/schnorr4/schnorr4.zippel`:

```
proto schnorr4<G: Group, F: Scalar<G>>(witness x: F, vkey g: G, instance h: G) where h == g * x {
    let r = random<F>;
    u <- g * r;
    c <- challenge<F>;
    z <- r + x * c;
    verify(g * z == u + h * c)
}
```

A `proto` takes generic curve/field parameters (`G: Group`, `F: Scalar<G>`),
then its parameters tagged `witness` (secret, known only to the prover),
`instance` (the public statement), `vkey` (a public parameter the verifier
reads, such as a generator or verifying key) or `pkey` (a parameter only the
prover reads, such as a proving key), and an optional `where` clause stating the
relation being proven. The body samples randomness (`random<F>`), draws challenges
(`challenge<F>`), computes messages with `<-`, and ends in a `verify(...)`
check.

### 4. Check it

```bash
cargo zcheck examples/schnorr4/schnorr4.zippel
```

`zippel-check` runs everything `compile` does, with no harness or inputs needed:
parsing, the semantic checks, type checking, and splitting the protocol into
prover and verifier programs. The last step rejects a `verify` that depends on a
`witness`, a `pkey` argument, or a `random` value, since the verifier never
sees those. Checking happens at concrete sizes: set a `Size` parameter with
`--size NAME=VALUE` (repeatable). For parameters you leave unset, `zippel-check`
chooses small defaults where possible. If checking fails, try supplying sizes
appropriate for your protocol. A pass only covers the sizes printed on the
status line.

### 5. Write the example's Rust module

Create `examples/schnorr4/main.rs`. You need two functions: one that builds
valid inputs for your protocol, and a public `spec()` that tells the shared
harness how to run it.

For the Schnorr protocol above, sample a secret `x` and a generator `g`, then
compute `h = g * x` so the inputs satisfy the protocol's relation:

```rust
use ark_std::UniformRand;
use backend::{ArkBls12_381, Backend, Value};
use lang::id::{Tid, Vid};
use share::Ctx;

use crate::common;

fn make_inputs(_sizes: &Ctx<Tid, usize>) -> Ctx<Vid, Value<ArkBls12_381>> {
    let mut rng = rand::rngs::OsRng;
    let x = <ArkBls12_381 as Backend>::F::rand(&mut rng);
    let g = <ArkBls12_381 as Backend>::G1::rand(&mut rng);
    let h = g * x;

    Ctx::from_iter([
        (Vid::new("x"), Value::Scalar(x)),
        (Vid::new("g"), Value::g1(g)),
        (Vid::new("h"), Value::g1(h)),
    ])
}

pub fn spec() -> common::ExampleSpec<ArkBls12_381> {
    common::ExampleSpec {
        source: "examples/schnorr4/schnorr4.zippel",
        run_defaults: &[],
        analysis_defaults: &[],
        validate: None,
        make_inputs,
        analyses: &[
            common::Analysis::Completeness,
            common::Analysis::Soundness(&[2]),
        ],
    }
}
```

Adapt this module to your protocol:

- Choose the concrete curve in `ExampleSpec<...>` and use the same curve for the
  input values.
- Set `source` to your `.zippel` file's path from the repository root.
- In `make_inputs`, return a value for every `witness`, `instance`, `vkey`, and `pkey`
  argument. The keys must be the exact argument names in the source. Compute
  public claims from the generated witness, as `h` is computed from `x` above,
  so the resulting instance satisfies your relation.
- List the analyses you want the harness to run in `analyses`, registering only
  those that pass. Soundness needs the protocol's transcript count for each
  challenge round: Schnorr has one round and uses `Soundness(&[2])`. Omit
  soundness if you have not established those parameters.

If your protocol declares sizes, give each one a value in both default sets.
`run_defaults` is what `run`, CI and PR benchmarks use: choose sizes where one
`run` takes a few seconds, for example `&[("S", 10)]`. `analysis_defaults` is
what `analyze` uses: choose the smallest sizes that exercise every code path,
including both recursive and base cases, for example `&[("S", 1)]`. In
`make_inputs`, read a size with `let n = common::size(sizes, "N");` and use it
for input lengths and any size-dependent calculations. See
[the IPA module](examples/ipa/main.rs) for a sized example. Schnorr has no size
parameters, so both sets are `&[]` and `make_inputs` ignores `_sizes`.

Start with `validate: None`. If your input generator needs additional size
constraints, supply a callback that returns `Err` with an explanation for
unsupported sizes; see [Spartan](examples/spartan/main.rs) for an example. The
shared harness calls it before generating inputs.

The harness handles compilation, command-line arguments, timing and result
printing. Your module only supplies the inputs and the specification above.

### 6. Compile and run

```bash
cargo zrun run schnorr4
cargo zrun analyze schnorr4
cargo zrun analyze schnorr4 soundness --backend singular
cargo zrun run schnorr4 --help
# For an example with sizes:
cargo zrun run ipa --size S=4
cargo zrun analyze ipa completeness --size S=2
```

Use `run` to check that your generated inputs produce a proof the verifier
accepts. Use `analyze` to run a registered analysis, or omit the pass name to
run all analyses you registered. Analyses use `ark-gb` by default; to use
`--backend singular`, install Singular and make it available on `PATH`.

Try your example at its defaults and at other supported sizes. Supply sizes with
repeated `--size NAME=VALUE` flags. If you supply any, include every `Size`
parameter: explicit sizes replace the entire default set. Use your example's
`--help` to see both default sets and its registered analyses.
