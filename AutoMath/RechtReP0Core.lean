module

public import AutoMath.RechtReP0Core.Defs
public import AutoMath.RechtReP0Core.Patterns
public import AutoMath.RechtReP0Core.Perm
public import AutoMath.RechtReP0Core.Level
public import AutoMath.RechtReP0Core.Certificate
public import AutoMath.RechtReP0Core.Weights

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Core for products of length eight

A certificate consists of two invariant kernels on words of length at most four without repeated
letters and of polynomial matrices for twelve shapes. The frame identity is checked with one table
for every number of pairs instead of one family of features for every shape. The tables are reduced
to the families of `RechtReL7Core`, whose bridge gives the operator inequality.
-/
