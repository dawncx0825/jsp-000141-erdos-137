import UpTensorLetter

namespace Erdos137.Calibration
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open scoped Classical BigOperators
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P] {m : P → ℕ} (p : P) (t : Fin (m p))
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Profiles]
    (M : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K))
    {X : Fin (m p) → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (A : ∀ i, Env (X i)) {b : ℕ} (c : Fin b → Cut)
    (f : ∀ i, Fin b → OtherWords p t → X i → 𝓞 K)
    (hf : ∀ i u h, (A i).Typed (c u).J (f i u h))
    (T : ∀ i, Test K (A i)) (W : WindowPrice.System K)

def letterPrior : Test K (Env.pi A) :=
  ∑ i, (T i).pull (show (Env.pi A).Local (A i) (fun x => x i) from fun _ _ _ h => h i)

def letterBatch (d : Word m → ℝ) (i : Fin (m p)) :=
  batch c (letterForm p t M f i) (letter_typed p t M A c f hf i) (T i)
    (fun g => d (plainWords p t (g,i)))

theorem pack_letter (hp : M p = 1) (d : Word m → ℝ) :
    pack M c (letters p t f) (letters_typed p t A c f hf) (letterPrior p A T) d =
      letterPrior p A (letterBatch p t M A c f hf T d) := by
  unfold pack batch letterPrior letterBatch
  simp only [batch,map_add,sum_add_distrib,map_sum]
  apply congrArg (_ + ·)
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i u => ∑ g : OtherWords p t,
    (Test.tap ⟨c u, letterForm p t M f i u g, letter_typed p t M A c f hf i u g,0⟩
      (d (plainWords p t (g,i)))).pull
      (show (Env.pi A).Local (A i) (fun x => x i) from fun _ _ _ h => h i))]
  refine sum_congr rfl fun u _ => ?_
  rw [← (plainWords p t).sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun g _ => ?_
  simp only [Test.tap,Test.pull_run,Cmd.pull]
  exact congrArg (fun z => Test.run (.tap z) (d (plainWords p t (g,i))))
    (Tap.ext rfl (letters_row p t M f hp u g i) rfl)

theorem pack_letter_cost (hp : M p = 1) (d : Word m → ℝ) :
    W.C.cost (pack M c (letters p t f) (letters_typed p t A c f hf) (letterPrior p A T) d) =
      ∑ i, W.C.cost (letterBatch p t M A c f hf T d i) := by
  rw [pack_letter p t M A c f hf T hp]
  exact W.C_transfer.cost_pi (A:=A) _

def letterNet (d : Word m → ℝ) (ω : ℝ) (base : Fin (m p) → ℝ) (i : Fin (m p)) :=
  W.C.cost (letterBatch p t M A c f hf T d i) / (b * (Fintype.card (OtherWords p t):ℝ) * ω) -
    base i

theorem measured_letters (hp : M p = 1) (d : Word m → ℝ) (ω : ℝ) (base : Fin (m p) → ℝ) :
    measured M c (letters p t f) (letters_typed p t A c f hf) (letterPrior p A T)
      W ω (𝔼 i, base i) d = 𝔼 i, letterNet p t M A c f hf T W d ω base i := by
  unfold letterNet measured
  rw [pack_letter_cost p t M A c f hf T W hp, expect_sub_distrib,
      ← Fintype.card_congr (plainWords p t),Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  apply congrArg (· - _)
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin,← sum_div]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.pack_letter
#print axioms Erdos137.Calibration.measured_letters
