import GeomLedger

/- Ordinary letters use opposite logarithmic pivots. Their expected
   nominal norm charge and the radial entropy correction recover the
   fee exactly, including any archimedean denominator debt. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Ordinary
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Joint Real NumberField
open scoped Classical BigOperators
variable {D E X : Type} [Field E] [NumberField E] [Fintype D]
  {A : Env X} {κ : ℝ}

theorem edge {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (hl : r < 1) (z : ℝ) :
    let m := p * (1-r)
    let L := log m/2-z
    m/2 + edgeFee p (p*r) L (-L) = m*(psi r + z) := by
  have h := sub_pos.mpr hl
  dsimp only
  rw [edgeFee,entropy,entropy,log_mul hp.ne' hr.ne',log_mul hp.ne' h.ne',psi]
  field_simp
  ring

def debt (v : InfinitePlace E) (w : Win E A) (B : Band) (_ : ℝ) :=
  w.cut.I.mass * B.width * log (v (w.d : E))

omit [NumberField E] in
theorem pure (v : InfinitePlace E) (t : Test E A) (hp : t.Pure) :
    weigh (debt v) t = 0 := by
  induction t using Test.induct2 with
  | zero => exact map_zero _
  | tap a h => exact weigh_tap ..
  | win w B h =>
    have hw : w.d = 1 := (hp w B h (by simp [Test.win,Test.run])).1
    simp [debt,hw]
  | add a b ha hb =>
    obtain ⟨pa,pb⟩ := (Test.all_add ..).mp hp
    rw [map_add,ha pa,hb pb,zero_add]

theorem debt_eval (hk : 0 < κ) (t : Test E A) (hp : t.Pure) (Y : Joint.Rows E A) :
    (𝔼 σ : E →+* ℂ, κ * weigh (debt (InfinitePlace.mk σ)) (t + Y.test hk)) = Y.archDebt := by
  simp only [map_add,pure _ t hp,zero_add,Joint.Rows.test,map_sum,weigh_win,mul_sum]
  rw [expect_sum_comm,Joint.Rows.archDebt]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_expect]
  refine expect_congr rfl fun σ _ => ?_
  change κ * ((Y.W i).cut.I.mass * ((Y.D i).scale κ hk).width * log ‖σ (Y.W i).d‖) = _
  simp only [Joint.Rows.weight,Band.width,Band.lo_scale,Band.hi_scale]
  have := (Y.D i).pos
  have := (Y.D i).hi_pos
  field_simp

variable [Finite X] (P : Mux E A Unit D 1)

def mass (g : Factor) (i : D) :=
  g.val * (P.win i).cut.I.mass * (P.base i).width

def low (g : Factor) (v : InfinitePlace E) (i : D) :=
  log (mass P g i)/2 - ((P.win i).rms + log (v ((P.win i).d : E)))

omit [Fintype D] in
theorem edge_eval (g : Factor) (v : InfinitePlace E) (i : D) :
    mass P g i / 2 + edgeFee (g.val*P.weight i) (g.val*Clock.q P i)
      (low P g v i) (-low P g v i) =
    g.val * ((Cmd.win (P.win i) (P.base i)).fee +
      debt v (P.win i) (P.base i) (P.top i 0)) := by
  have hl := (P.base i).pos
  have hu := (P.base i).hi_pos
  have hm : mass P g i = (g.val * P.weight i) * (1 - ratio (P.base i)) := by
    unfold mass weight ratio Band.width
    field_simp
  have hq : g.val * Clock.q P i = (g.val * P.weight i) * ratio (P.base i) := by
    unfold Clock.q weight ratio
    field_simp
  have hw : 0 < g.val * P.weight i := mul_pos g.property (div_pos (P.win i).cut.I.mass_pos hl)
  unfold low
  rw [hm,hq,edge hw (ratio_pos _) (ratio_lt _),← hm]
  simp only [mass,Cmd.fee,debt,ratio]
  ring

end Erdos137.Relative.Multiplex.Ordinary
#print axioms Erdos137.Relative.Multiplex.Ordinary.edge_eval
#print axioms Erdos137.Relative.Multiplex.Ordinary.debt_eval
