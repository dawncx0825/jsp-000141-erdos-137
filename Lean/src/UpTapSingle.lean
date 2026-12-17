import UpTapValid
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

open Erdos137.Relative
open NeutralSubstitution (cooling denominators prime_log_pos)
attribute [local instance] Reading.finite Reading.nonempty
variable [IsGalois ℚ K] [Profiles] [JetAPI K] (P : WindowPrice.System K)
    {f : ℕ → ℝ → ℝ} {R : Reading K} (M : Markers f R)
    (ok : Rows K R.env → Prop)

namespace Family
variable {I' : ι → Type} [∀ i, Fintype (I' i)] [∀ i, DecidableEq (I' i)]
    (Y : ∀ i, Bundle K (I' i) R.env)
    (H : ∀ (_ : FinPlace K) (i : ι), Matrix (I' i) (I' i) (𝓞 K))
    (w : ∀ (_ : FinPlace K) (i : ι), I' i → ℝ)
    (I₀ : Band) (δ : ℝ) (good : FinPlace K → Prop)
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)

def single (Y : Bundle K I R.env) [DecidableEq I]
    (H : FinPlace K → Matrix I I (𝓞 K)) (w : FinPlace K → I → ℝ)
    (I₀ : Band) (δ : ℝ) (good : FinPlace K → Prop)
    (d : ℝ) (σ : Gal(K/ℚ)) (D : Band) :=
  ∃ U : Matrix I I K, U.det ≠ 0 ∧
  (∀ (v : InfinitePlace K) k l, v (U k l) ≤ exp (-(d * D.hi))) ∧
  (∀ v ∈ R.S, ∃ Q : Matrix I I K, U = Q * conjugate σ (H v) ∧
    ∀ k l u, D.lo ≤ u → u ≤ D.hi → v.abv (Q k l) ≤ exp (u*w v l)) ∧
  (∀ v ∉ R.S, ∀ r : ℝ, r ∈ Set.Icc (0:ℝ) 1 →
    (v.resPrime ∈ denominators I₀ D → good v ∧ r = cooling I₀ δ v.resPrime) →
    ∀ L : ScaledModel v R.κ, [L.WindowLaws] →
      point Y σ D U (R.neutral.scale r) r L R.κ_pos)

theorem of_single (σ : Gal(K/ℚ)) (D : Band)
    (h : ∀ i, single (Y i) (fun v => H v i) (fun v => w v i) I₀ δ good (d i) σ D) :
    fits Y H w I₀ δ good d σ D := by
  choose U hU using h
  exact ⟨U,fun i => (hU i).1,fun i => (hU i).2.1,fun v hv i => (hU i).2.2.1 v hv,
    fun v hv r hr hh L _ i => (hU i).2.2.2 v hv r hr hh L⟩

theorem tap_read (ha : arranged M Y H w) (i : ι) (r : ℝ) {L : ScaledModel v R.κ} :
    (((Y i).taps 0).scale r).read L ≤ (R.neutral.scale r).read L := by
  rw [ha.1,map_add,Test.read_add]
  apply le_sup_of_le_right
  rw [taps,map_sum,Test.read_sum]
  exact Finset.le_sup (f:=fun i => (((Y i).taps 0).scale r).read L) (mem_univ i)

end Family
end
end Erdos137.Taps
#print axioms Erdos137.Taps.Family.of_single
#print axioms Erdos137.Taps.Family.tap_read
