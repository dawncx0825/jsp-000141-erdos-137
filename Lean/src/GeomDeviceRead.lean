import GeomDeviceEval

/- The unmodified letter and the sum of local polynomial corrections
   are paid by the same page context, including the zero prelude. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Clock.Device
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor ProbeCalculus Profile WindowPrice WindowPrice.Mux Finset Cascade MvPolynomial
open Hermite Prelude
open scoped Classical
variable {K X D I : Type} [Field K] [NumberField K]
  [Fintype D] [DecidableEq D] {A : Env X} {n q : ℕ}
  {c : I ↪ D} (B : Device K c n) (P : Mux K A Unit D 1) (g : Factor)
  {v : FinPlace K} {κ T M u H r₀ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule (P.grid g n) v κ} (R : S.Run T L)
  {w : Axes c n → ℝ} (W : Chart L (shiftWeight w M))
  [Finite X] [Nonempty X] {a : Sector} {V : Read L.series R.env}

theorem drive_fed (p : Live c n q) (hp : ((P.grid g n).win p.val.1.val).cut = .full a)
    (hl : R.live = true) {G : ℝ → ℝ}
    (hs : Bracket.Fund R V (.full a) G (Bracket.raw R
      (Bracket.position (P.grid g n) p.val.1.val p.val.2.val))) :
    Bracket.Fed R V a G (drive P g R p) := by
  rcases p with ⟨⟨p,j⟩,h⟩
  cases j using Fin.cases with
  | zero =>
    have hd : drive P g R (⟨(p,0),h⟩ : Live c n q) = 0 := by
      funext b x
      simp only [drive,base,Fin.cases_zero,map_zero,Pi.zero_apply]
    rw [hd]
    exact Bracket.Fed.zero
  | succ j =>
    simp only [Fin.val_succ,Bracket.position,dite_eq_left j.isLt] at hs
    exact Bracket.source_fed R p.val hp j hl hs

structure Valid (v : FinPlace K) (w : Axes c n → ℝ) (M : ℝ)
    (hw : ∀ q, Layer.Order.Weights (ν c P g) w (fun p : Live c n q => p.val) M) : Prop where
  main : ∀ q, q < last D n + 2 → Layer.Transfer v (hw q) (B.wire q)
  side : ∀ q, q < last D n + 2 → ∀ p t,
    (∀ d ∈ (B.side q p t).support, v.abv ((B.side q p t).coeff d) ≤ 1) ∧
      High (shiftWeight w M) (w p.val - M) (B.side q p t)

variable {γ : Selected c n → Fin (n+1+1) → ℝ}
  (b : ∀ p, Bounds (P.grid g n) p.val (γ p) u H r₀)
  (ht : ∀ p : Selected c n, Late (P.grid g n) p.val u H T)
  {hw : ∀ q, Layer.Order.Weights (ν c P g) w (fun p : Live c n q => p.val) M}

set_option maxHeartbeats 700000 in
theorem pulse_fed [Profiles] (p : Live c n q)
    (hc : ∀ k : Selected c n, ((P.grid g n).win k.val).cut = .full a)
    (hl : R.live = true) (hn : S.h = 1) (hv : Bracket.cap R ≤ V)
    (hs : Bracket.Fund R V (.full a) ((profile c P g b ht p.val.1).G p.val.2.val)
      (Bracket.raw R (Bracket.position (P.grid g n) p.val.1.val p.val.2.val)))
    (hm : M ≤ H/2*r₀) (h : B.Valid P g v w M hw)
    (hd : Cascade.D (profile c P g b ht p.val.1).column (p.val.2.val+1) = w p.val) :
    Bracket.Fed R V a ((profile c P g b ht p.val.1).G p.val.2.val) (B.pulse P g R W p) := by
  rw [pulse_eq]
  apply (drive_fed P g R p (hc _) hl hs).add
  apply Bracket.Fed.sum
  intro t
  have hq : q < last D n + 2 := by
    have h₁ := final_time c p.val.1
    have h₂ := p.property
    omega
  obtain ⟨hi,hp⟩ := h.side q hq p t
  exact feed_fed c P g b ht p t.1.val.1 t.1.val.2 t.1.property R (B.twist t.2) t.2 W
    (B.side q p t) (hc _) hn hv hm hi (by rw [hd]; exact hp)

end Erdos137.Relative.Multiplex.Clock.Device
#print axioms Erdos137.Relative.Multiplex.Clock.Device.pulse_fed
