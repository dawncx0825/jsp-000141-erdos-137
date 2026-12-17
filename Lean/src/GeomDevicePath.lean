import GeomDeviceSafe

/- At deformation value one every path collapses to its original
   prefix products. The terminal has no signal coefficient. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Clock.Device
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone Sensor WindowPrice WindowPrice.Mux Finset Cascade MvPolynomial Hermite Newton
open scoped Classical
variable {K X D I F : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
  [Fintype D] [DecidableEq D] {A : Env X} {n : ℕ}
  {c : I ↪ D} (B : Device K c n) (P : Mux K A Unit D 1) (g : Factor)
  (e : K →+* F) {l : ℝ} (x : (P.grid g n).Assign l)
  {v : FinPlace K} {M : ℝ} {w : Axes c n → ℝ}
  {hw : ∀ q, Layer.Order.Weights (ν c P g) w (fun p : Live c n q => p.val) M}

def datum (p : Selected c n) (j : Fin (n+2)) : F :=
  Fin.lastCases (lastValue P g x p) (letterAt P g e x p) j

theorem telescope {R : Type} [CommRing R] {m : ℕ} (V a : Fin (m+1) → R) (s : ℕ → R)
    (first : s 0 = V 0 * s 1)
    (step : ∀ j : Fin m, s (j.val+1) = a j.castSucc + V j.succ * s (j.val+2))
    (tail : s (m+1) = a (Fin.last m)) :
    s 0 = ∑ j, (∏ i ∈ Iic j, V i) * a j := by
  let f (j : Fin (m+1)) := (∏ i ∈ Iic j, V i) * s (j.val+1)
  have hf : f 0 = s 0 := by
    have hi : Iic (0 : Fin (m+1)) = {0} := by ext; simp
    rw [first]
    simp [f,hi]
  have ht : f (Fin.last m) = (∏ i ∈ Iic (Fin.last m), V i) * a (Fin.last m) := by
    simp [f,tail]
  have he (j : Fin m) :
      (∏ i ∈ Iic j.castSucc, V i) * a j.castSucc = f j.castSucc - f j.succ := by
    have hi : Iic j.succ = insert j.succ (Iic j.castSucc) := by
      ext i
      simp only [mem_Iic,mem_insert,Fin.le_def,← Fin.val_inj,Fin.val_succ,Fin.val_castSucc]
      omega
    have hn : j.succ ∉ Iic j.castSucc := by simp [Fin.le_def]
    simp only [f,hi,prod_insert hn,Fin.val_succ,Fin.val_castSucc,step j]
    ring
  have hh : ∑ j : Fin m, f j.castSucc + f (Fin.last m) = f 0 + ∑ j : Fin m, f j.succ :=
    (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
  rw [Fin.sum_univ_castSucc,← ht,← hf]
  simp_rw [he]
  rw [sum_sub_distrib]
  linear_combination -hh

set_option maxHeartbeats 750000 in
theorem seed (h : B.Safe) (hv : B.Valid P g v w M hw) (p : Selected c n) :
    specialize (B.node P g e x p 0) = ∑ j : Fin (n+2),
      (∏ i ∈ Iic j, MvPolynomial.X (p,i)) * C (datum P g e x p j) := by
  apply telescope (fun i => MvPolynomial.X (p,i)) (fun j => C (datum P g e x p j))
    (fun j => specialize (B.node P g e x p j))
  · let t : Live c n (beginAt c p+0) := ⟨(p,0),rfl⟩
    simpa only [t,base,Fin.cases_zero,map_zero,zero_add,Fin.val_zero] using
      B.reset_step P g e x h hv t
  · intro j
    let t : Live c n (beginAt c p+j.succ.val) := ⟨(p,j.succ),rfl⟩
    simpa only [t,base,Fin.cases_succ,Fin.val_succ,datum,Fin.lastCases_castSucc] using
      B.reset_step P g e x h hv t
  · rw [node_tail,datum,Fin.lastCases_last]
    exact MvPolynomial.eval₂Hom_C _ _ _

end Erdos137.Relative.Multiplex.Clock.Device
#print axioms Erdos137.Relative.Multiplex.Clock.Device.seed
