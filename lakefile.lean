import Lake
open Lake DSL

package «lean-bell-nonlocality» where
  version := v!"0.1.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

lean_lib BellNonlocality where
  srcDir := "lean"
