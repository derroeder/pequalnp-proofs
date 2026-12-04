import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143207 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608480567158461781 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
