import UpTapPack
namespace Erdos137.Taps
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real NumberField Filter Finset Cone ProbeCalculus WindowPrice Profile
open scoped Classical
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [Fintype I]
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series} {c : Cut} {D : Band} {t : ℝ}

open Erdos137.Relative.Joint
variable {X : Type} {A : Env X} {ι : Type} [Fintype ι]

open Erdos364.Relative
namespace Family
variable {I' : ι → Type} [∀ i, Fintype (I' i)]
  (Y : ∀ i, Bundle K (I' i) A)
  {n : ℕ} (D' : Gal(K/ℚ) → Fin n → Band)
  (M : ∀ i, Gal(K/ℚ) → Fin n → Matrix (I' i) (I' i) K)
  {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (hk : 0 < κ)

def rows := pack fun i => (Y i).star D' (M i) (hd i)

def taps (d : ι → ℝ) := ∑ i, (Y i).taps (d i)

theorem total :
    (rows Y D' M hd).test hk = ∑ i, ((Y i).star D' (M i) (hd i)).test hk := pack_test _ _

theorem size :
    (rows Y D' M hd).count =
    (Fintype.card Gal(K/ℚ) * ∑ i, Fintype.card (I' i)) * n := by
  unfold rows
  rw [pack_card,mul_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [Bundle.star,Bundle.rows,Fintype.card_prod,Fintype.card_fin]
  ring

theorem band (q : Band → Prop) (h : ∀ σ j, q (D' σ j)) :
    ∀ j, q ((rows Y D' M hd).D j) := by
  apply pack_band _ q
  exact fun _ _ => h _ _

theorem pure [Finite X] [Nonempty X] : (taps Y 0).Pure := by
  unfold taps
  refine sum_induction _ (fun t : Test K A => t.Pure) (fun _ _ h₁ h₂ =>
    (Test.all_add ..).mpr ⟨h₁,h₂⟩) (by simp [Test.Pure]) ?_
  exact fun i _ => (Y i).pure _

variable [Finite X] [Nonempty X] [Profiles] [IsGalois ℚ K] [JetAPI K]
    (P : WindowPrice.System K)

def accepted (p : Nat.Primes) (V : Test K A) := ∀ i, (Y i).supplied P p V

theorem cheap : Cheap P (accepted Y P) (taps Y 0) :=
  Cheap.sum _ fun i => (Y i).low_cost P _ fun _ _ h => h i

theorem accept [∀ i, DecidableEq (I' i)] {p : Nat.Primes}
    (h : ∀ i σ j, (M i σ j).det ≠ 0)
    (hc : ∀ σ, Neutral.OrbitCover (Module.finrank ℚ K) p (D' σ)) :
    accepted Y P p ((rows Y D' M hd).test hk) := by
  rw [total]
  intro i
  rw [← IsGalois.card_aut_eq_finrank ℚ K,Nat.card_eq_fintype_card] at hc
  refine (Y i).supplies_mono ((Y i).supplies D' (M i) (hd i) hk P p (h i) hc) ?_
  exact Finset.single_le_sum (f:=fun j => ((Y j).star D' (M j) (hd j)).test hk) (fun _ _ => by exact zero_le) (mem_univ i)

end Family
end
end Erdos137.Taps
#print axioms Erdos137.Taps.Family.size
#print axioms Erdos137.Taps.Family.accept
#print axioms Erdos137.Taps.Family.cheap
