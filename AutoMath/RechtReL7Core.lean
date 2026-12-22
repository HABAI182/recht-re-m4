module

public import AutoMath.RechtReL7Core.Defs
public import AutoMath.RechtReL7Core.ZPoly
public import AutoMath.RechtReL7Core.SDD
public import AutoMath.RechtReL7Core.RGS
public import AutoMath.RechtReL7Core.WordOp
public import AutoMath.RechtReL7Core.Count
public import AutoMath.RechtReL7Core.Gram
public import AutoMath.RechtReL7Core.Family
public import AutoMath.RechtReL7Core.L7Bridge
public import AutoMath.RechtReL7Core.Norm
public import AutoMath.RechtReL7Core.Identity
public import AutoMath.RechtReL7Core.Certificate
public import AutoMath.RechtReL7Core.Features

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Shared core for products of length six and seven

A certificate consists of two invariant kernels on words of length at most three and of polynomial
matrices for fourteen families of features. The core turns finite checks on this data, which the
kernel evaluates by `decide +kernel`, into the norm inequality for all `n ≥ n₀` and all dimensions.
-/
