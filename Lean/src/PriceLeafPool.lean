import PriceLeafBatch
import PriceLeafCost
import UpPool
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up
open Erdos137.Relative.Joint
open scoped Classical
noncomputable section
variable {E X : Type} [Field E] [NumberField E] {A : Env X}
  {I : Type} [Fintype I] {t κ : ℝ} (m : Mesh t) (W : I → Actual E)
  (c : I → ℝ) (hc : ∀ i, 0 < c i) (hk : 0 < κ)
  {b : ℕ} (hb : 0 < b) {ω : I → ℝ} (C : ∀ i, Current E A b (ω i))
  (H : ℝ) {Y : I → ℝ} (hy : ∀ i, 0 ≤ Y i)

def leafPool := ∑ i, ∑ j, leafWindows ((C i).typed j) m (W i) hk (hc i) H

theorem scale_leafPool (s : ℝ) :
    (leafPool m W c hc hk C H).scale s = leafPool m W c hc hk C (s*H) := by
  simp only [leafPool,leafWindows,Test.win,map_sum,Test.scale_run]

theorem leafPool_eq :
    (∑ i, (groups m W c C H hc hk hb hy i).test) = leafPool m W c hc hk C H := by
  let f i := ∑ j, leafWindows ((C i).typed j) m (W i) hk (hc i) H
  have he (i : {i // live m W i}) : (groups m W c C H hc hk hb hy i).test = f i.val :=
    batch_windows m (W i) hk (hc i) H (C i) hb (hy i) i.property
  rw [sum_congr rfl (fun i _ => he i)]
  have hs := Fintype.sum_subtype_add_sum_subtype (live m W) f
  have hz (i : {i // ¬ live m W i}) : f i.val = 0 := by
    have hs' (σ : Gal(E/ℚ)) : m.active (W i) σ = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun j hj => i.property ⟨σ,⟨j,hj⟩⟩
    simp [f,leafWindows,hs']
  rw [sum_eq_zero (fun i _ => hz i), add_zero] at hs
  exact hs

theorem pool_eq (p : Padding) (rest : Test E A) :
    (pool m W c C H p rest hc hk hb hy).test =
      (pool m W c C H p rest hc hk hb hy).rest + leafPool m W c hc hk C H := by
  rw [pool,show_catalog,sum_add_distrib,leafPool_eq]
  simp only [catalog,add_assoc]
end
end Erdos137.Price
#print axioms Erdos137.Price.pool_eq
#print axioms Erdos137.Price.scale_leafPool
