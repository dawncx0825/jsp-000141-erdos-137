import UpPolarLower
import UpTensorPack
namespace Erdos137.Calibration
open Finset NumberField Erdos137.Scalar.Frame.Polar
open scoped Classical
noncomputable section
variable {K P : Type} [Field K] [NumberField K] [Fintype P] [DecidableEq P]
  {m : P → ℕ} {n : ℕ} (M : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K))
  (e : Fin n ≃ (∀ i, Fin (m i)))
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price Erdos137.Scalar.Frame
open OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter ProbeCalculus.BProbe
open scoped BigOperators
variable {α β : Type}

variable (R : Ledger K P α β m) (N : ℕ)
  [IsGalois ℚ K] [Profiles] {v : FinPlace K} {B : ℝ}
  {Y : Type} [Fintype Y] [Nonempty Y] {A : Env Y}

  {b : ℕ} (c : Fin b → Cut)
  (Φ : Fin b → ((∀ r, Fin (m r)) → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
  (ha : ∀ u i, A.Typed (c u).J (datum (Φ u) i))
open WindowPrice Profile
variable (T : Test K A) (W₀ : WindowPrice.System K)




variable [Nonempty (Word m)] {X σ : Type} [Finite X] [Nonempty X]
    {A₀ : Env X} [Fintype σ] [Nonempty σ]
    (F R : σ → Test K (A₀.prod A)) (D : σ → Test K A₀)
    (d H : Word m → ℝ) (ω B₀ : ℝ)

local notation "V₀" => pack M c Φ ha T d
local notation "V₁" => pack M c Φ ha T H
local notation "fee₀" => ((b:ℝ) * (ω*B₀))

def Paired {κ : ℝ} (L : ScaledModel v κ) :=
  ∃ U : σ → Read L.series (fun _ => A₀.prod A),
    (∀ i, Read.Interp (1/2) ((F i).read L) ((R i).read L) (U i)) ∧
    (∀ i, ((D i).read L).left (fun _ => A) ≤ U i) ∧
    (∀ i, ((V₀).read L).right (fun _ => A₀) ≤ U i)

def Raised {κ : ℝ} (L : ScaledModel v κ) :=
  ∀ u : Fin b, Pool (fun i => (F i).read L) (fun i => (R i).read L) ((V₀).read L)
    (fun Z => (Z ⊔ univ.sup (taps (A:=A) M L (c u) (Φ u) H)).cost - Z.cost ≤
      ProbeCalculus.BProbe.scale L.U (c u).J B₀)

theorem batch_witness {κ : ℝ} (L : ScaledModel v κ)
    (hω : ∀ u, (c u).J.mass = ω)
    (hp : Paired M c Φ ha T F R D d L)
    (hr : Raised M c Φ ha T F R d H B₀ L) :
    SweepWitness v F R D V₀ V₁ fee₀ L := by
  obtain ⟨U,hU,hl,hg⟩ := hp
  refine ⟨U,hU,hl,hg,b,fun u => univ.sup (taps (A:=A) M L (c u) (Φ u) H),
    fun u => ProbeCalculus.BProbe.scale L.U (c u).J B₀,?_,?_,hr⟩
  · simp only [pack,batch_read]
    exact sup_le_sup le_sup_left le_rfl
  simp only [ProbeCalculus.BProbe.scale_apply,hω,← map_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,le_refl]

theorem batch_lower (hω : ∀ u, (c u).J.mass = ω) (ht : T.Pure)
    (hf : ∀ i, (F i).Pure) (hr : ∀ i, (R i).Pure) (hd : ∀ i, (D i).Pure)
    (hw : ∀ κ > 0, ∀ L : ScaledModel v κ,
      Paired M c Φ ha T F R D d L ∧ Raised M c Φ ha T F R d H B₀ L) :
    W₀.C.cost V₁ - fee₀ ≤
      ∑ i, (Fintype.card σ:ℝ)⁻¹ *
        (1/2 * W₀.C.cost (F i) + 1/2 * W₀.C.cost (R i) - W₀.C.cost (D i)) :=
  price_lower W₀ v F R D _ _ _ hf hr hd (pack_pure M c Φ ha T ht d)
    (pack_pure M c Φ ha T ht H)
    (fun κ hk L => batch_witness M c Φ ha T F R D d H ω B₀ L hω
      (hw κ hk L).1 (hw κ hk L).2)

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.batch_lower


