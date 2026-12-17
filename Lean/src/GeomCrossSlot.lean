import GeomShiftScore

/- Every actual local letter on this slice is available, including
   conjugate inputs and functions of both the input and noise. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Clock
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor ProbeCalculus Profile WindowPrice WindowPrice.Mux Filter Finset Cascade Prelude
open scoped Classical
variable {K X D I : Type} [Field K] [Fintype D] [DecidableEq D] {A : Env X}
    (c : I ↪ D) (P : Mux K A Unit D 1) (g : Factor)
    {n q : ℕ} {T u B r₀ M : ℝ}
    {γ : Selected c n → Fin (n+1+1) → ℝ}
    (b : ∀ p, Bounds (P.grid g n) p.val (γ p) u B r₀)
    (ht : ∀ p : Selected c n, Late (P.grid g n) p.val u B T)
    (p k : Live c n q) (j : Fin (n+1)) (hj : k.val.2.val = j.val+1)

def tapAt : (P.grid g n).Noise := ⟨k.val.1.val,j.castSucc,(P.grid g n).core k.val.1.val⟩

def reserve (p : Live c n q) (T B : ℝ) :=
  Prelude.top (P.grid g n) T p.val.1.val (p.val.2.val+1) - B/16

include hj in
theorem reserve_page (hB : 0 ≤ B) :
    reserve c P g p T B ≤ (P.grid g n).off ((P.grid g n).page k.val.1.val j) * T := by
  rw [reserve,pre c P g p,← pre c P g k,hj,Mux.page_off,Prelude.top]
  push_cast
  linarith only [hB]

include hj b ht in
theorem reserve_tap :
    reserve c P g p T B ≤ (P.grid g n).level 1 T (tapAt c P g k j) := by
  rw [reserve,pre c P g p,← pre c P g k,hj,tapAt,← level_eq]
  have h := (abs_le.mp ((b k.val.1).heights (ht k.val.1) (j.val+1))).1
  rw [Fin.val_castSucc]
  linarith only [h]

variable [NumberField K] {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule (P.grid g n) v κ} (R : S.Run T L)
  [Finite X] [Nonempty X] {cut : Cut} {V : Read L.series R.env} [Profiles]
  (f : ∀ t : L.ι, X → Seed (R.b t.1) → L.R t)

def letter : signal L R.Data := fun t x =>
  f t (x.1 ((P.grid g n).page k.val.1.val j)) (x.2 (tapAt c P g k j))

include hj in
set_option maxHeartbeats 700000 in
theorem funded (hn : S.h = 1) (hv : Bracket.cap R ≤ V)
    (hf : ∀ᶠ t in L.U, (R.env t).Typed cut.I (letter c P g k j R f t))
    (hm : M ≤ B/2*r₀) {m : ∀ t, L.R t} {d : ℝ} (hd : L.Val m d)
    (hs : Cascade.D (profile c P g b ht p.val.1).column (p.val.2.val+1) - M ≤ d) :
    Bracket.Fund R V cut ((profile c P g b ht p.val.1).G p.val.2.val)
      (fun t x => m t * letter c P g k j R f t x) := by
  let a := (b p.val.1).fit (ht p.val.1)
  have h₀ := a.reserve_nonneg (show p.val.2.val < n+1+2 by omega)
  have h₁ := reserve_page c P g p k j hj (b p.val.1).budget.le (T := T)
  have h₂ := reserve_tap c P g b ht p k j hj
  have hc (r : ℝ) (hr : 0 < r) := a.correction (show p.val.2.val+1 < n+1+2 from Nat.succ_lt_succ p.val.2.isLt) hm hs hr
  exact Bracket.Fund.correction hv (a.strip.available _ (by omega))
    ⟨(P.grid g n).page k.val.1.val j,tapAt c P g k j,f,reserve c P g p T B,d,m,hd,h₀,by rw [Mux.Schedule.raiseBy,hn,one_mul]; exact h₁,
      by rw [hn]; exact h₂,hf,hc⟩

include hj in
set_option maxHeartbeats 700000 in
theorem funded_poly (hn : S.h = 1) (hv : Bracket.cap R ≤ V)
    (hf : ∀ᶠ t in L.U, (R.env t).Typed cut.I (letter c P g k j R f t))
    (hm : M ≤ B/2*r₀) {α : Type} {w : α → ℝ} (W : Chart L w)
    (Q : MvPolynomial α K)
    (hi : ∀ d ∈ Q.support, v.abv (Q.coeff d) ≤ 1)
    (hs : High w (Cascade.D (profile c P g b ht p.val.1).column (p.val.2.val+1) - M) Q) :
    Bracket.Fund R V cut ((profile c P g b ht p.val.1).G p.val.2.val)
      (fun t x => W.coeff Q t * letter c P g k j R f t x) := by
  let a := (b p.val.1).fit (ht p.val.1)
  have h₀ : 0 < Cascade.D (profile c P g b ht p.val.1).column (p.val.2.val+1) - M :=
    lt_of_lt_of_le (mul_pos a.budget (a.positive.trans_le (a.lower _)))
      (a.net_score (Nat.succ_lt_succ p.val.2.isLt) hm)
  let y : Q.support → signal L R.Data := fun d t x =>
    W.reduced d.val (Q.coeff d.val) t * letter c P g k j R f t x
  have hy (d : Q.support) :
      Bracket.Fund R V cut ((profile c P g b ht p.val.1).G p.val.2.val) (y d) := by
    obtain ⟨l,hl,hd⟩ := W.poly_value hs h₀ hi d
    exact funded c P g b ht p k j hj R f hn hv hf hm hd hl
  apply (Bracket.Fund.sum hy).congr
  refine .of_forall fun t => ?_
  funext x
  simp only [y,Finset.sum_apply,Chart.coeff,sum_mul]

end Erdos137.Relative.Multiplex.Clock
#print axioms Erdos137.Relative.Multiplex.Clock.funded
#print axioms Erdos137.Relative.Multiplex.Clock.funded_poly
