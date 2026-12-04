import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142958 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9857478863247690956 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [0, 1]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
