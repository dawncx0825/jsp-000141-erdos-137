import ScalarFrameOutputChain
namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow Alphabet
open Real (log exp)
open scoped Classical BigOperators
noncomputable section
variable {K ι P Q Z : Type} [Field K] [NumberField K]
    {S : ι → Sector} {t e h w : ℝ} {n d : ℕ} {p : Q → P → Fin n → ι}
    {H : Q → ℝ} {I : P → Fin n → Sector} {T : Finset P} {J : Sector}
    {weight : P → ℝ}
    [Fintype Z] (b : Module.Basis Z ℤ (𝓞 K))

omit [NumberField K] in
theorem within_add {x y : 𝓞 K} (hx : Within b w x) (hy : Within b w y) :
    Within b (w+log 2) (x+y) := by
  intro i
  rw [map_add,Pi.add_apply,Int.cast_add,Real.exp_add,Real.exp_log (by norm_num)]
  exact (abs_add_le _ _).trans ((add_le_add (hx i) (hy i)).trans_eq (by ring))

variable [Fintype ι] (u : Tape K ι S t) (a : Pass K ι p t)
def factorSize := radius b (n:=1) (fun j => fun _ => (a.s j).factor)
def digitSize := radius b (n:=1)
  (fun z : Σ j, (a.s j).Digit => fun _ => (a.s z.1).lift z.2)
def growth := max (factorSize b a + multCost b) (digitSize b a) + log 2

theorem growth_nonneg : 0 ≤ growth b a :=
  add_nonneg ((radius_nonneg _ _).trans (le_max_right _ _)) (Real.log_nonneg (by norm_num))

theorem standard_digit :
    digitSize (RingOfIntegers.basis K) a ≤ log a.v.resPrime.val := by
  refine radius_le _ _ (log_prime_pos _).le fun z _ => ?_
  exact Step.lift_within (a.s z.1) z.2

def size := radius b (n:=1) (fun z : ι × u.X => fun _ => u.f z.1 z.2)

theorem size_nonneg : 0 ≤ size b u := radius_nonneg _ _

theorem append_size : size b (append u a) ≤ size b u + growth b a := by
  refine radius_le _ _ (add_nonneg (size_nonneg b u) (growth_nonneg b a)) ?_
  rintro ⟨j,x,y⟩ _
  let W := size b u + max (factorSize b a + multCost b) (digitSize b a)
  have h₁ : Within b (factorSize b a) (a.s j).factor :=
    Shadow.fits b (n:=1) (fun i _ => (a.s i).factor) j 0
  have h₂ : Within b (size b u) (u.f j x) :=
    Shadow.fits b (n:=1) (fun z : ι × u.X => fun _ => u.f z.1 z.2) (j,x) 0
  have h₃ : Within b (digitSize b a) ((a.s j).lift (y j)) :=
    Shadow.fits b (n:=1) (fun z : Σ i, (a.s i).Digit => fun _ => (a.s z.1).lift z.2)
      ⟨j,y j⟩ 0
  have hm : factorSize b a + size b u + multCost b ≤ W := by
    unfold W
    linarith only [le_max_left (factorSize b a + multCost b) (digitSize b a)]
  have hd : digitSize b a ≤ W :=
    (le_max_right _ _).trans (le_add_of_nonneg_left (size_nonneg b u))
  rw [growth,← add_assoc]
  exact within_add b (Within.mono b (Within.mul b h₁ h₂) hm) (Within.mono b h₃ hd)

def archLoss := log (1+worst (fun σ : K →+* ℂ => ∑ i, ‖σ (b i)‖))

theorem archLoss_nonneg : 0 ≤ archLoss b :=
  Real.log_nonneg (le_add_of_nonneg_right (worst_nonneg _))

theorem arch (j : ι) (σ : K →+* ℂ) (x : u.X) :
    ‖σ (u.f j x)‖ ≤ exp (size b u + archLoss b) := by
  have hx : Within b (size b u) (u.f j x) :=
    Shadow.fits b (n:=1) (fun z : ι × u.X => fun _ => u.f z.1 z.2) (j,x) 0
  rw [Real.exp_add,archLoss,Real.exp_log (add_pos_of_pos_of_nonneg zero_lt_one (worst_nonneg _))]
  exact (inside_arch b hx σ).trans (mul_le_mul_of_nonneg_left
    ((le_worst (fun τ : K →+* ℂ => ∑ i, ‖τ (b i)‖) σ).trans
      (le_add_of_nonneg_left zero_le_one)) (Real.exp_pos _).le)

omit [NumberField K] in
theorem width_bound {Y : P → ℝ} (C : Circuit K P n e weight I d T J)
    (hY : ∀ l, Y l ≤ w) (ℓ : ℝ) :
    C.width b Y ℓ ≤ C.width b (fun _ => w) ℓ := by
  induction C with
  | leaf l _ _ M => exact add_le_add (hY l) le_rfl
  | gate _ _ _ _ _ _ ih ik =>
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ih ik) le_rfl) le_rfl)
      le_rfl) le_rfl

variable [Fintype Q] (F : Factory K Z Q n e H weight I d T J)
def circuitFee (w : ℝ) :=
  ∑ q, (gateCount (F.D q):ℝ) * rate (Nat.card (Fin n × Z))
    (levelTop (H q) (d+T.card)) ((F.D q).width F.b (fun _ => w) F.ℓ) F.ℓ

theorem allowance_le (p : Q → P → Fin n → ι) (hw : size F.b u ≤ w) :
    F.allowance (Alphabet.before u.f p) ≤ circuitFee F w := by
  refine sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hh := Runtime.level_nonneg (F.pos q) (d+T.card)
  have h₁ : F.size (Alphabet.before u.f p) q ≤ (F.D q).width F.b (fun _ => w) F.ℓ := by
    refine width_bound F.b _ (fun l => le_trans ?_ hw) _
    refine radius_le _ _ (size_nonneg F.b u) fun x i => ?_
    exact Shadow.fits F.b (n:=1) (fun z : ι × u.X => fun _ => u.f z.1 z.2) (p q l i,x) 0
  unfold rate
  gcongr

end
end Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms append_size
#print axioms standard_digit
#print axioms arch
#print axioms allowance_le
