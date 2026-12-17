import UpPolarBlend
import UpPolarBatch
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


variable {κ : ℝ} (L : ScaledModel v κ) {γ : Type} [Fintype γ]
    (E : γ × Fin n ≃ Word m) (o : γ → ℝ) (r : ℕ → ℝ)
    (G : Fin b × γ → (Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
open Erdos137.Scalar.Frame.Clear

theorem common_batch
    (he : ∀ u g i, G (u,g) (basis i) = wordForm M (Φ u) (E (g,i)))
    (hd : ∀ g i, d (E (g,i)) = mid (o g) r) :
    (V₀).read L = T.read L ⊔ tapsAt L.series A (fun j : Fin b × γ => c j.1) G (fun j => mid (o j.2) r) := by
  rw [pack,batch_read]
  apply congrArg ((T.read L) ⊔ ·)
  unfold tapsAt levels segment
  apply le_antisymm
  · refine Finset.sup_le fun u _ => Finset.sup_le fun j _ => ?_
    obtain ⟨⟨g,i⟩,rfl⟩ := E.surjective j
    refine le_trans ?_ (le_sup (mem_univ (u,g)))
    refine le_trans ?_ (le_sup (mem_univ i))
    dsimp only
    rw [he,hd]
  refine Finset.sup_le fun j _ => Finset.sup_le fun i _ => ?_
  rcases j with ⟨u,g⟩
  refine le_trans ?_ (le_sup (mem_univ u))
  refine le_trans ?_ (le_sup (mem_univ (E (g,i))))
  dsimp only
  rw [he,hd]

variable (P Q : σ → Matrix (Fin n) (Fin n) (𝓞 K))
    (X₀ : σ → Fin b × γ → (Fin n → 𝓞 K) →ₗ[𝓞 K] (X → 𝓞 K))
    (T₀ : σ → Test K A₀) {height : ℝ}

theorem common_paired
    (he : ∀ u g i, G (u,g) (basis i) = wordForm M (Φ u) (E (g,i)))
    (hd : ∀ g i, d (E (g,i)) = mid (o g) r)
    (hx : ∀ l, (D l).read L = (T₀ l).read L ⊔
      tapsAt L.series A₀ (fun j : Fin b × γ => c j.1) (X₀ l) (fun j => mid (o j.2) r))
    (h : RowSet P Q (fun j : Fin b × γ => o j.2) r (fun j : Fin b × γ => c j.1) X₀ G (fun i => (F i).read L)
      (fun i => (R i).read L) ((V₀).read L)
      (fun i => ((T₀ i).read L).left (fun _ => A) ⊔ (T.read L).right (fun _ => A₀)) height) :
    Paired M c Φ ha T F R D d L := by
  refine ⟨_,h.both,?_,?_⟩
  · intro l
    rw [hx,Read.left,Read.comap_sup (.of_forall fun _ => Env.local_fst)]
    exact sup_le_sup le_sup_left le_sup_left
  intro l
  rw [common_batch M c Φ ha T d L E o r G he hd,Read.right,Read.comap_sup (.of_forall fun _ => Env.local_snd)]
  exact sup_le_sup le_sup_right le_sup_right

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.common_paired



