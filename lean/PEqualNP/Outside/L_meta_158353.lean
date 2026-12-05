import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158353 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835207592084801536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [1, 3]⟩, ⟨.not, [4]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [8, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
