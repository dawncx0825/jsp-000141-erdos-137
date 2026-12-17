import PriceBandQuote
import PriceMainMark

namespace Erdos137.Scalar.Frame
open Erdos137.Relative Erdos137.Shift.Band Sink Erdos137.Price
open NumberField Finset Module Erdos137.Up Sink.Cyclotomic
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] {M X Z r q : ℕ} [NeZero M]
  {ζ : E} {hζ : IsPrimitiveRoot ζ M} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] {hF : finrank ℚ F = 2}
  {Y : ℝ} {A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E} {hd : ∀ j, (A j).det ≠ 0}
  {p : (family hζ hm hf hF Y A hd).Table} {Q : Boards hζ hm hf hF Y Z}
  (d : Display hζ hm hf hF Y A hd r q True p Q)
  {w k : ℕ} (hw : 2*Z ≤ k*w) {t : ℝ} (ht : (X:ℝ) ≤ t) {u : E} {hu : u^2=3}
  (P : Layout (family hζ hm hf hF Y A hd) Q r q w k t
    (mainMeter (2*(r*q)) u) (mainMeter_det hu (2*(r*q))))


def selectedOrder (N X : ℕ) (β : Bool) {v : ℝ} (hv : 1 ≤ v) : Fin (2*N+1) → ℕ :=
  if hx : v < X then
    let c := currentCell hv hx
    clipped N (c.1.val%9) (if β then cellOrder c.1.val c.2 else 0) N N
  else 0

theorem selectedOrder_mono (N X : ℕ) (β : Bool) {v : ℝ} (hv : 1 ≤ v) :
    Monotone (selectedOrder N X β hv) := by
  unfold selectedOrder
  split
  · exact clipped_monotone ..
  exact monotone_const

private theorem slot_action {J G U : Type} (f : J → G) (l : G → U)
    (σ : G) (v : ℝ) (a : J × Cell X)
    (h : Up.slot f X l σ v = .inl a) : f a.1 = σ := by
  unfold Up.slot at h
  split at h
  next he =>
    have e := Sum.inl.inj h
    exact e ▸ (he.choose_spec.1 : f he.choose.1 = σ)
  contradiction

private theorem changed {n : ℕ} {A B : Matrix (Fin n) (Fin n) E} (ha : A.det ≠ 0)
    (h : A = B) : ∃ hb, (change A ha).symm = (change B hb).symm := by
  subst B
  exact ⟨ha,rfl⟩

set_option maxHeartbeats 1800000 in
include d hw ht in
theorem paid_route (l : ℕ) (σ : Gal(E/ℚ)) {v : ℝ} (hv : 1 ≤ v)
    (z : Fin 2 → 𝓞 E) {a : E} (ha : (z 1:E) = (z 0:E)*a)
    (hA : ∀ x, A x = Up.markMatrix a x) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2*(r*q)
    let V := Erdos137.Up.entry hζ hm hf C (fun i => i.val) act Q r n w k t
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
    let m := fun i => spanLines r n (Fintype.card (C.J i))
    let L := splitCount (hu:=hu) P
    let o := position m k L
    letI := reading o (pos_injective L) (n+1)
    let θ := (baseEquiv hF).symm σ
    let M₀ := selectedOrder (r*q) X θ.2 hv
    let d₀ := Sum.elim M₀ (fun j => cutVal t σ v (U j))
    let f := quoteFactor (hu:=hu) P l σ hv
    ∃ (R : (Fin (n+1) → E) ≃ₗ[E] (Fin (n+1) → E))
      (x : Fin (n+1) ⊕ Whole m k → Whole m k → E)
      (W : Fin (n+1) ⊕ Whole m k → Fin (n+1) ⊕ Whole m k → E),
      (∀ j b, (rowDen θ.1 z j:E)*(∑ i, x j i * rows P l i b) =
         (paidRow θ.1 z d₀ j b:E) + (rowDen θ.1 z j:E)*W j b) ∧
      (∀ j b, W j b ≠ 0 → o (part b) < o (part j)) ∧
      ∀ b, 0 < b → f b ≠ 0 ∧ ExactCut (fun i => cutVal t σ v (V i)) d₀ b
        (obsMatrix (actions P l) R) (fun i => x i.val) (f b ^ 2) := by
  intro C act n V U m L o θ M₀ d₀ f
  let _ := reading o (pos_injective L) (n+1)
  obtain ⟨M₁,R,hr,hi,ho,hh⟩ := actual_quoted (hu:=hu) d hw ht P l σ hv
  have hlabel (i) (c : C.J i × Cell X)
      (hc : Up.slot (act i) X (hζ.autToPow ℚ) σ v = .inl c) :
      (C.slice i).label c.1 = θ :=
    (baseEquiv hF).injective ((slot_action _ _ _ _ _ hc).trans
      ((baseEquiv hF).apply_symm_apply σ).symm)
  have he : M₁ = M₀ := by
    rcases lt_or_ge v (X:ℝ) with hx|hx
    · obtain ⟨i,c,hc,he,hq⟩ := hi hx
      rw [hq]
      unfold M₀ selectedOrder
      rw [dite_eq_left hx]
      change clipped _ (c.2.1.val%9)
        (if ((C.slice i).label c.1).2 then cellOrder c.2.1.val c.2.2 else 0) _ _ = _
      rw [hlabel i c hc,he]
    unfold M₀ selectedOrder
    rw [dite_eq_right (not_lt.mpr hx),ho hx]
  subst M₁
  obtain ⟨x,Z₀,W,heq,hw',hm',ha',hz,hcut⟩ :=
    principal_rows (actions P l) R L (fun i => cutVal t σ v (V i))
      (fun i => cutVal t σ v (U i)) M₀ f (selectedOrder_mono ..) hh
  have hR (i) (hp : 0 < M₀ i) :
      ∃ h, R = (change (rho n (Up.markMatrix a θ)) h).symm := by
    obtain ⟨j,c,hc,_,rfl⟩ := hr i hp
    apply changed
    change rho n (A ((C.slice j).label c.1)) = _
    rw [hlabel j c hc,hA]
  have hpaid := paid_eq θ.1 z d₀ R Z₀ hz hm' ha' ha θ.2 hR
  refine ⟨R,x,W,?_,hw',hcut⟩
  intro j b
  rw [hpaid,← mul_add]
  exact congrArg _ (heq j b)
end
end Erdos137.Scalar.Frame
#print axioms Erdos137.Scalar.Frame.paid_route
