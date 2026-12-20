import Lake
open Lake DSL

package mmk

@[default_target]
lean_lib Mmk where
  leanOptions := #[⟨`warningAsError, true⟩]
