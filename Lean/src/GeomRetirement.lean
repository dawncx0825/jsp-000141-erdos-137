import GeomRetained

/- The final head may be any typed signal obtainable at its G
   profile from the saved readings. All slot defects occur once. -/
noncomputable section
namespace Erdos137.Relative.Cascade.Async
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone ProbeCalculus Profile Filter Finset Sensor
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {X : L.ι → Type}
  [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
  {A : ∀ k, Env (X k)} {I : Type} [Fintype I] {n m : ℕ} {a u B : ℝ}

structure Bank (R V : Read L.series A) (c : Cut)
    (z : I → Column (n+1) a u B) (x : I → ℕ → signal L X) : Prop where
  paid : R ≤ V
  G : ∀ i j, j ≤ n → (L.view c .id a ((z i).G j)).read (x i j) ≤ V
  F : ∀ i j, j < n → (L.view c .id a ((z i).F (j+1))).read (x i (j+1)) ≤ V

variable (start : I → ℕ)
set_option maxHeartbeats 1400000 in
theorem reprice [L.WindowLaws] [Bose] (R : Read L.series A) (c : Cut)
    (z : I → Column (n+1) a u B) (x : I → ℕ → signal L X)
    (hx : ∀ j, j ≤ n → typed A c (fun i => x i j))
    (last : ∀ i, start i + n ≤ m)
    (step : ∀ q < m, Step start R c z x q)
    (tail : layer A c a (fun i => (z i).G n) (fun i => x i n) ≤ R)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : 0 ≤ B)
    (y : I → signal L X) (hy : typed A c y)
    (cover : ∀ V, Bank R V c z x → layer A c a (fun i => (z i).G 0) y ≤ V) :
    (layer A c a (fun i => (z i).F 0) y).UB R
      (∑ i, (toll L c.J (z i).base + Asymptotic.const L.U
        (4*((n+1 : ℕ):ℝ)*B*u - c.J.mass *
          (∑ j ∈ range (n+1), (z i).δ j / (z i).l j)))) := by
  let F := atTime (A := A) start c a (hold z) x n
  let G := atTime (A := A) start c a (fun i => (z i).G) x n
  let charge (i : I) (j : ℕ) :=
    (L.view c .id a ((z i).F j)).defect (L.view c .id a ((z i).G j))
  let fee (p : I × Fin (n+1)) := if p.2.val = 0 then 0 else charge p.1 p.2.val
  let e (q : ℕ) := ∑ p ∈ active start n q, fee p
  have h₁ (q) (_ : q ≤ m) : (F q).UB (G q) (e q) := by
    refine Read.ub_finset_sup fun p _ => ?_
    by_cases h : p.2.val = 0
    · simp only [fee,h,hold,ite_true]
      exact Read.ub_refl _
    simp only [fee,h,hold,ite_false]
    exact Probe.read_ub (hx _ (Nat.le_of_lt_succ p.2.isLt) p.1) _ _
  have h₂ : G m ≤ R := by
    refine Finset.sup_le fun p hp => ?_
    have hp' : start p.1 + p.2.val = m := (mem_filter.mp hp).2
    have hj : p.2.val = n := by have := last p.1; omega
    rw [hj]
    exact (Finset.le_sup (f := fun i => (L.view c .id a ((z i).G n)).read (x i n))
      (mem_univ p.1)).trans tail
  obtain ⟨V,hV,hq,h⟩ := save_all R F G e m h₁
    (fun q _ => retire start R c z x hx last step tail q) h₂
  have hz : Bank R V c z x := by
    refine ⟨hV,?_,?_⟩
    · intro i j hj
      have hm : start i+j ≤ m := by have := last i; omega
      have hs : (i,⟨j,Nat.lt_succ_of_le hj⟩) ∈ active start n (start i+j) :=
        mem_filter.mpr ⟨mem_univ _,rfl⟩
      exact (member start c a (fun i => (z i).G) x hs).trans (hq _ hm).1
    intro i j hj
    have hm : start i+(j+1) ≤ m := by have := last i; omega
    have hs : (i,⟨j+1,Nat.succ_lt_succ hj⟩) ∈ active start n (start i+(j+1)) :=
      mem_filter.mpr ⟨mem_univ _,rfl⟩
    have hf := (member start c a (hold z) x hs).trans (hq _ hm).2
    simpa only [hold,Nat.succ_ne_zero,ite_false] using hf
  have ht : (layer A c a (fun i => (z i).F 0) y).UB
      (layer A c a (fun i => (z i).G 0) y) (∑ i, charge i 0) :=
    Read.ub_finset_sup fun i _ => Probe.read_ub (hy i) _ _
  have he : (∑ q ∈ range (m+1), e q) = ∑ p, fee p := by
    refine sum_fiberwise_of_maps_to (g := time start) ?_ fee
    intro p _
    rw [mem_range,time]
    have := last p.1
    omega
  rw [he,Fintype.sum_prod_type] at h
  refine ((ht.mono le_rfl (cover V hz)).trans h).weaken ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have ha : charge i 0 + ∑ j : Fin (n+1), fee (i,j) =
      ∑ j : Fin (n+1), charge i j.val := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ (f := fun j => charge i j.val)]
    simp [fee]
  rw [ha,add_comm (toll L c.J (z i).base),← sub_le_iff_le_add]
  have hh := toll_defect L c (z i).radial_F
    (z i).available (z i).radial_base (z i).positive hu hb ((z i).bound hu hu' hb)
  rw [← Fin.sum_univ_eq_sum_range] at hh
  exact hh

end Erdos137.Relative.Cascade.Async
#print axioms Erdos137.Relative.Cascade.Async.reprice
