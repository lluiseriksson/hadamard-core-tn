import Lake
open Lake DSL

package hadamard_core_tn where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target]
lean_lib HadamardCoreTN where
  srcDir := "."

lean_lib AuditAxioms where
  srcDir := "."
