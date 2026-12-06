import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26080 : (
  ∀ (d : ℕ) (pos neg : Fin d → Fin d → Prop),
    ((∃ S : Finset (Fin d), (∃ a : Fin d, a ∈ S ∧ ∃ b : Fin d, b ∉ S ∧ pos a b) ∧
        (∀ a : Fin d, a ∈ S → ∀ b : Fin d, b ∉ S → ¬ neg a b)) ↔
     (∃ a b : Fin d, pos a b ∧ ¬ Relation.ReflTransGen neg a b))
  ) := by
  intro d pos neg
  constructor
  · rintro ⟨S, ⟨a, ha, b, hb, hab⟩, hS⟩
    have key : ∀ x, Relation.ReflTransGen neg a x → x ∈ S := by
      intro x hx
      induction hx with
      | refl => exact ha
      | tail _ hyz ih =>
        by_contra hz
        exact hS _ ih _ hz hyz
    exact ⟨a, b, hab, fun h => hb (key b h)⟩
  · rintro ⟨a, b, hab, hnr⟩
    classical
    refine ⟨Finset.univ.filter (fun x => Relation.ReflTransGen neg a x), ⟨a, ?_, b, ?_, hab⟩, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Relation.ReflTransGen.refl
    · simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hnr
    · intro x hx y hy hxy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact hy (hx.tail hxy)

