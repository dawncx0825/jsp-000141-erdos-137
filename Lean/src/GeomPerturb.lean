import GeomRational
import OAI.NumberTheory.Beal.Gauss.PolynomialFormula
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum

/-! The near-cancellation criterion for a correction at low cold
price. At a finite place use local domination only on the integral
numerator of the correction. -/
namespace Erdos137.Relative.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Gauss Cone Finset NumberField Real Filter
open scoped Classical BigOperators
noncomputable section

variable {A B K X ι : Type} [Field A] [Field B] [Field K] [NumberField K]
  [Fintype X] [Fintype ι] {i : K →+* A} {S : Gauss.System i}

def cost (S : Gauss.System i) (p : PriceAt S.B) (L : Layout Plane X) (T : X → A) :=
  p.price.real L (S.arena.emb ∘ T)

def err (s : Finset Plane) (ι : Type) [Fintype ι] :=
  Flat.width s * log (Fintype.card (Option ι))

theorem main_or_term (S : Gauss.System i) (p : PriceAt S.B)
    (L : Layout Plane X) {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (T B : X → A) (U : ι → X → A) (h : T = B + ∑ j, U j) (hn : T ≠ 0) :
    B ≠ 0 ∧ cost S p L T ≤ cost S p L B + err s ι ∨
    ∃ j, U j ≠ 0 ∧ cost S p L T ≤ cost S p L (U j) + err s ι := by
  let F : Option ι → X → A := fun o => o.elim B U
  have he : S.arena.emb ∘ T = ∑ o : Option ι, S.arena.emb ∘ F o := by
    rw [h,Fintype.sum_option]
    funext x
    simp [F,Finset.sum_apply]
  have hn' : ∑ o : Option ι, S.arena.emb ∘ F o ≠ 0 := by
    rw [← he]
    exact fun h' => hn (funext fun x => (map_eq_zero _).mp (congrFun h' x))
  obtain ⟨o,ho,hc⟩ := p.price.exists_term_real hs hL hn'
  rw [← he] at hc
  have hne : F o ≠ 0 := fun h' => ho (by rw [h']; funext; exact map_zero _)
  cases o with
  | none => exact Or.inl ⟨hne,hc⟩
  | some j => exact Or.inr ⟨j,hne,hc⟩

def correction (i : K →+* A) (z : ι → K) (U : ι → X → A) (j : ι) :=
  i (z j) • U j

theorem cold_survives (S : Gauss.System i)
    (L : Layout Plane X) {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (T : X → A) (hn : T ≠ 0) (z : ι → K) (U : ι → X → A)
    (h : ∀ j, U j ≠ 0 → cost S S.cold L (U j) + err s ι < cost S S.cold L T) :
    let B := T - ∑ j, correction i z U j
    B ≠ 0 ∧ cost S S.cold L T ≤ cost S S.cold L B + err s ι := by
  apply (main_or_term S S.cold L hs hL T _ (correction i z U)
    (sub_add_cancel _ _).symm hn).resolve_right
  rintro ⟨j,hj,hc⟩
  have hz : i (z j) ≠ 0 := fun h' => hj (by rw [correction,h',zero_smul])
  have hu : U j ≠ 0 := fun h' => hj (by rw [correction,h',smul_zero])
  have hne : S.arena.emb ∘ U j ≠ 0 := fun h' =>
    hu (funext fun x => (map_eq_zero _).mp (congrFun h' x))
  have he : S.arena.emb ∘ correction i z U j =
      S.arena.emb (i (z j)) • (S.arena.emb ∘ U j) := by
    funext x
    simp [correction]
  unfold cost at hc
  rw [he,real_smul _ _ ((map_ne_zero _).mpr hz) hne,S.cold_emb,
    trivAV_eq_one hz,log_one,zero_add] at hc
  exact (h j hu).not_ge hc

theorem local_perturb (hS : Core S)
    (L : Layout Plane X) {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (T : X → A) (z : ι → K) (U : ι → X → A)
    {v : FinPlace K} {t : ℝ} (ht : 0 < t) (ω : S.Ω v t) (b : ℝ)
    (hU : ∀ j x, IsIntegral ℤ (U j x))
    (hc : ∀ j, U j ≠ 0 → z j ≠ 0 → cost S S.cold L (U j) + t*log (v.abv (z j)) ≤ b)
    (hT : cost S (S.lab ω) L T ≤ b)
    (hn : T - ∑ j, correction i z U j ≠ 0) :
    cost S (S.lab ω) L (T - ∑ j, correction i z U j) ≤ b + err s ι := by
  rcases main_or_term S (S.lab ω) L hs hL _ T (fun j => -correction i z U j)
    (by rw [sum_neg_distrib,sub_eq_add_neg]) hn with ⟨_,h⟩|⟨j,hj,h⟩
  · exact h.trans (add_le_add hT le_rfl)
  refine h.trans (add_le_add ?_ le_rfl)
  have hz : z j ≠ 0 := fun h' => hj (by simp [correction,h'])
  have hu : U j ≠ 0 := fun h' => hj (by simp [correction,h'])
  have hne : S.arena.emb ∘ U j ≠ 0 := fun h' =>
    hu (funext fun x => (map_eq_zero _).mp (congrFun h' x))
  have he : S.arena.emb ∘ (-correction i z U j) =
      S.arena.emb (i (-z j)) • (S.arena.emb ∘ U j) := by
    funext x
    simp [correction]
  have hm := (map_ne_zero S.arena.emb).mpr ((map_ne_zero i).mpr (neg_ne_zero.mpr hz))
  unfold cost
  rw [he,real_smul _ _ hm hne,S.av_base ht,map_neg_eq_map,log_rpow (v.abv.pos hz),add_comm]
  exact (add_le_add (hS.dom ω L (hU j)) le_rfl).trans (hc j hu hz)

end
end Erdos137.Relative.Newton
#print axioms Erdos137.Relative.Newton.cold_survives
#print axioms Erdos137.Relative.Newton.local_perturb
