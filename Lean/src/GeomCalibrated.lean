import GeomPosted

/- Ordinary rms is an average over *all* embeddings. The realized
   squared energy need not be bounded by that average at each
   infinite place. Distribute the budget proportionally and prove
   that its mean remains unchanged. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Joint Real NumberField Filter
open scoped Classical BigOperators
variable {D E X : Type} [Field E] [NumberField E] [Fintype D]
  {A : Env X} [Finite X] {κ : ℝ} (G : Plan E A) (P : Mux E A Unit D 1)
  (hk : 0 < κ) (g : Factor) {n : ℕ}

namespace Ordinary

def noise (w : Win E A) : ℝ := if w.cut.J = w.cut.I then 1 else 3

def scale (w : Win E A) (v : InfinitePlace E) :=
  let := Fintype.ofFinite X
  noise w + exp (2*w.tau) * (𝔼 x : X, (v ((w.x x : E) / w.d))^2)

omit [Fintype D] in
theorem scale_mean (w : Win E A) :
    (𝔼 σ : E →+* ℂ, scale w (InfinitePlace.mk σ)) = exp (2*w.rms) := by
  unfold scale Win.rms
  simp only [expect_add_distrib,Fintype.expect_const,← mul_expect,mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  rw [exp_log]
  · rfl
  · exact add_pos_of_pos_of_nonneg (by split <;> norm_num)
      (mul_nonneg (exp_pos _).le (expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _))

def charge (v : InfinitePlace E) (i : D) :=
  (mass P g i / 2 / exp (2*(P.win i).rms)) * scale (P.win i) v

theorem mean :
    (𝔼 σ : E →+* ℂ, ∑ i, charge P g (InfinitePlace.mk σ) i) =
      ∑ i, mass P g i / 2 := by
  rw [expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [show (fun σ : E →+* ℂ => charge P g (InfinitePlace.mk σ) i) =
      (fun σ => (mass P g i / 2 / exp (2*(P.win i).rms)) * scale (P.win i) (InfinitePlace.mk σ))
      from rfl]
  rw [← mul_expect,scale_mean,div_mul_cancel₀ _ (exp_pos _).ne']

omit [Fintype D] in
theorem calibrate (v : InfinitePlace E) (i : D) :
    exp (2*low P g v i) * (v ((P.win i).d : E))^2 * scale (P.win i) v / 2 =
      charge P g v i := by
  have hm : 0 < mass P g i :=
    mul_pos (mul_pos g.property (P.win i).cut.I.mass_pos) (P.base i).width_pos
  have h : (v ((P.win i).d : E)) ≠ 0 := by
    simpa using (P.win i).ne
  have hd : 0 < v ((P.win i).d : E) := lt_of_le_of_ne (apply_nonneg _ _) h.symm
  rw [low,show 2 * (log (mass P g i) / 2 -
      ((P.win i).rms + log (v ((P.win i).d : E)))) =
    log (mass P g i) - 2*(P.win i).rms -
      (log (v ((P.win i).d : E)) + log (v ((P.win i).d : E))) by ring,
    exp_sub,exp_sub,exp_add,exp_log hm,exp_log hd,charge]
  field_simp

end Ordinary

namespace Calibrated

def ledger (n : ℕ) : Ledger E (D ⊕ G.Col) n :=
  { Posted.ledger G P hk g n with
    energy := fun v s => (∑ i, Ordinary.charge P ((G.mux P).factor g s) v i) +
      Posted.marks G hk ((G.mux P).factor g s) v }

variable [Nonempty X] {Y : Joint.Rows E A}

theorem covered (hp : G.rest.Pure) (h : Exact P (G.rest + Y.test hk)) :
    (ledger G P hk g n).Covered (G.mux P) G Y hk g := by
  intro s
  refine le_trans (le_of_eq ?_) (Posted.covered G P hk g hp h s)
  simp only [← mul_expect,Ledger.site,expect_add_distrib]
  congr 2
  simp only [ledger,Posted.ledger,expect_add_distrib,Ordinary.mean,Fintype.expect_const]

def Realization (W : Joint.Common E) (κ : ℝ) (hk : 0 < κ) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (G : Plan E A) {D : Type} [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1),
      ∃ b : D ⊕ G.Col → ℝ, ∀ᶠ n in atTop, ∀ g : Factor,
        (ledger G P hk g n).Supply (G.mux P) W g κ b

theorem price [IsTotallyComplex E] (W : Joint.Common E) (h : Realization W κ hk)
    (hp : G.rest.Pure) (ha : ∀ i, (G.group i).Admissible) :
    ∀ Y : Joint.Rows E A, Target W.P Erdos137.Up.loose G Y hk := by
  refine all_rows W hk ?_ G hp ha
  intro Z _ _ B M R hm _ I _ _ Q hQ
  obtain ⟨b,hb⟩ := h M Q
  exact ⟨b,hb.mono (fun m h₁ a => ⟨ledger M Q hk a m,covered M Q hk a hm hQ,h₁ a⟩)⟩

end Calibrated
end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.Ordinary.calibrate
#print axioms Erdos137.Relative.Multiplex.Calibrated.price
