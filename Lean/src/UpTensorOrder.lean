import UpTensorMoment
import Mathlib.Data.Fin.Tuple.Sort

namespace Erdos137.Calibration
open Finset
open scoped Classical
noncomputable section

/-- Depth ties are broken using the number of predecessors. -/
theorem descending {X : Type} [Fintype X] [PartialOrder X] (d : X → ℝ) (hd : Antitone d) :
    ∃ e : Fin (Fintype.card X) ≃ X, Monotone e.symm ∧ Antitone (d ∘ e) := by
  let S := fun x : X => univ.filter (fun y => y ≤ x)
  let key := fun x => toLex (-d x, (S x).card)
  have hkey : StrictMono key := by
    intro x y hxy
    refine Prod.Lex.toLex_lt_toLex.mpr ?_
    rcases (hd hxy.le).lt_or_eq with h|h
    · exact Or.inl (neg_lt_neg h)
    refine Or.inr ⟨congrArg Neg.neg h.symm,card_lt_card ⟨?_,?_⟩⟩
    · exact fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2.trans hxy.le⟩
    · exact fun hs => hxy.not_ge (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ y,le_rfl⟩))).2
  let e₀ := (Fintype.equivFin X).symm
  let e := (Tuple.sort (key ∘ e₀)).trans e₀
  have he : Monotone (key ∘ e) := Tuple.monotone_sort (key ∘ e₀)
  refine ⟨e,?_,?_⟩
  · intro x y h
    rcases h.eq_or_lt with rfl|hxy
    · exact le_rfl
    by_contra! hn
    have hx : key y ≤ key x := by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using he hn.le
    exact (hkey hxy).not_ge hx
  · intro i j hij
    by_contra! hn
    exact (Prod.Lex.toLex_lt_toLex.mpr (Or.inl (neg_lt_neg hn)) :
      key (e j) < key (e i)).not_ge (he hij)

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.descending
