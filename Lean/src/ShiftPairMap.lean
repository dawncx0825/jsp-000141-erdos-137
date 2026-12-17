import ShiftPairInvariant
import ShiftPairBalanced

namespace Erdos137.Shift.Pair
open Finset
noncomputable section
variable {M : ℕ} {w v f g : ℕ → ℝ → ℝ}

def move {α : Type*} (c : (ZMod M)ˣ) (f : ℕ → α) (i : ℕ) := f ((c.val.val * i)%M)

theorem move_eq {α : Type*} (hM : M.Prime) (c : (ZMod M)ˣ) (f : ℕ → α)
    (i : ↥(tags M)) : move c f i.val = f (relabel hM c i).val := by
  rw [move,relabel_val]

theorem attach_map (hM : M.Prime) (c : (ZMod M)ˣ) {F G : ↥(tags M) → ℝ}
    (h : ∀ i, F i = G (relabel hM c i)) :
    ∑ i ∈ (tags M).attach, F i = ∑ i ∈ (tags M).attach, G i := by
  refine sum_bij (fun i _ => relabel hM c i) (fun i _ => mem_attach _ _) ?_ ?_ (fun i _ => h i)
  · exact fun i _ j _ he => (relabel hM c).injective he
  · exact fun j _ => ⟨(relabel hM c).symm j,mem_attach _ _,(relabel hM c).apply_symm_apply _⟩

theorem tags_map (hM : M.Prime) (c : (ZMod M)ˣ) {F G : ℕ → ℝ}
    (h : ∀ i : ↥(tags M), F i.val = G (relabel hM c i).val) :
    ∑ i ∈ tags M, F i = ∑ i ∈ tags M, G i := by
  rw [← sum_attach (tags M) F,← sum_attach (tags M) G]
  exact attach_map hM c h

theorem directed_map (hM : M.Prime) (c : (ZMod M)ˣ) (a X : ℝ)
    (hw : ∀ i : ↥(tags M), w i.val = v (relabel hM c i).val)
    (hf : ∀ i : ↥(tags M), f i.val = g (relabel hM c i).val) :
    directed a X M w f = directed a X M v g := by
  unfold directed downRow
  refine tags_map hM c fun j => sum_congr rfl fun n _ => tags_map hM c fun i => ?_
  rw [link_relabel hM c,hw,hf]

theorem polarized_map (hM : M.Prime) (c : (ZMod M)ˣ) (a X : ℝ)
    (hw : ∀ i : ↥(tags M), w i.val = v (relabel hM c i).val)
    (hf : ∀ i : ↥(tags M), f i.val = g (relabel hM c i).val) :
    polarized a X M w f = polarized a X M v g := by
  rw [polarized,polarized,directed_map hM c a X hw hf,directed_map hM c a X hf hw]
  congr 2
  unfold diagRow
  refine tags_map hM c fun j => tags_map hM c fun i => ?_
  rw [diagonal_relabel hM c,hw,hf]

end
end Erdos137.Shift.Pair
#print axioms Erdos137.Shift.Pair.polarized_map
