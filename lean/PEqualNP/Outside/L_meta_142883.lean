import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142883 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462663158333455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [4, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [6, 8]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
