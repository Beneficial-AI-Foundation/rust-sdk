# Differential check of the exact `Authority` model

Compares the Lean definitions `ExtModel.authorityTryFrom`, `authorityHost` and `authorityPortU16`
(`formal/trusted/Rmcp/FunsExternal.lean`, human decision HVD3) with `Authority::try_from(&str)`, its
error kind, `host()` and `port_u16()` of `http = "=1.6.0"`. Results and what they do not show:
[`../README.md`](../README.md), "Exact `Authority` (decision HVD3)".

- `gen.py`: the inputs, one `category hex` per line; enumerations and `random.Random(20261217)`, so
  every run gives the same file.
- `rdiff/`: prints the crate's outcome of each input (built with `--locked`, in the scratch copy).
- `Diff.lean.in`: prints the model's outcome in the same form; run as compiled code with
  `lake env lean --run`, not by the kernel.
- `run.sh`: runs the three and compares the two outputs. From the repository root, after
  `cd formal && lake build RmcpExternal`:

```
formal/trusted/evidence/http-authority-diff/run.sh formal <new scratch directory>
```
