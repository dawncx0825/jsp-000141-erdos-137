import PriceSharedLen
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets Finset
open Erdos364.Relative Scalar Erdos137.Scalar.Frame Erdos137.Relative
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ E]
  {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Algebra K E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  (v : FinPlace E) {b : Budget v.resPrime} {P : Prism v.resPrime E}
  (T : Jets.Frame L P b) (I : Sector)
  {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
  {m : α → ℕ} {k n : ℕ}
  (V U : Whole m k → Actual E) (r : ℕ) (X : ℝ)
  {B : Type} [Fintype B] (D : B → Band) (t : B → ℝ)
  (d : B → Branch E r → Fin (n+1) → ℕ) (f : Flag F) {χ : ℂ_[v.resPrime]} {ω : ℝ}
  (hω : 0 ≤ ω) (hχ : ‖χ‖ = Real.exp (-ω))
  (z : Fin 2 → 𝓞 E)
  (Y : γ → Fin (n+1) ⊕ Whole m k → 𝓞 E) (a : Whole m k → γ)
  (o : Option (Whole m k) → ℕ) (C : ℝ)

local notation "Z" => Fin (n+1) ⊕ Whole m k
local notation "Γ" => γ ⊕ (Fin (n+1) ⊕ Whole m k)

def nominal (top : Option (Whole m k) → ℝ) (i : B) :=
  (D i).len * (scalarMass v U r X (t i) (fun j => top (some j)) +
    (depthSum (d i):ℝ)*top none)

def SharedBatch (P : Prism v.resPrime E) (value : B → ℝ) : Prop :=
    ∃ c : ℝ, 0 ≤ c ∧ (n:ℝ)/2*f.w ≤ c ∧ ∀ R : ℝ, ∃ l : ℕ, ∀ (H : ℝ)
      (top : Option (Whole m k) → ℝ) (s : ℕ), [NeZero s] →
      R ≤ H → Pace o top R c →
      (∀ i j k, marks v r X (t i) (V j) k * (natDepth v.resPrime s /
        (v.resPrime.val:ℝ)^k.1.val) ≤ (D i).lo * (H-R)) →
      ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} {b : Budget v.resPrime}
      (T : Jets.Frame L P b) (I : Sector),
      r ≤ b.shifts → v.resPrime.val * H ≤ b.energy → ∀ hd : l ≤ b.n,
      let Pre := (tap H : BProbe L I (fun _ => Γ → ModO E s)).pull
        (FlagOverlap.lower (dvd_mul_right s (v.resPrime.val ^ b.n)))
      ∃ Q : BProbe L I (fun _ => Γ → ModO E (s * v.resPrime.val ^ b.n)),
        Pre ≤ Q ∧ Q.Ceil H ∧
        Q ≤ Pre ⊔ tapRows I (s * v.resPrime.val ^ b.n) univ (hotRows f Y) (panelDepth top R n f γ) ∧
        Q ≤ Pre ⊔ (univ.sup (fun i => actualRegister v T I V r X (t i)
          (sources v (b:=b) a (Z)) (D i) H)).pull
          (FlagOverlap.lower (dvd_mul_left (v.resPrime.val^b.n) s)) ∧
        Q ≤ Pre ⊔ (tap R : BProbe L I (fun _ => Γ → ModO E (s*v.resPrime.val^l))).pull
          (FlagOverlap.lower (Nat.mul_dvd_mul_left s (pow_dvd_pow v.resPrime.val hd))) ∧
        ∑ i, (value i + nominal v U r X D t d top i) ≤ Q.cap - Pre.cap

theorem choose_scale (p : Nat.Primes) (r : ℕ) (R : ℝ) :
    ∃ e : ℕ, ∀ j ≤ r, p.val * R ≤ e * threshold p j := by
  obtain ⟨C,hC⟩ := (Set.finite_range (fun j : Fin (r+1) => p.val*R / threshold p j.val)).bddAbove
  obtain ⟨e,he⟩ := exists_nat_gt C
  exact ⟨e,fun j hj => (div_le_iff₀ (threshold_pos p j)).mp
    ((hC (Set.mem_range_self (⟨j,Nat.lt_succ_of_le hj⟩ : Fin (r+1)))).trans he.le)⟩

variable {v V U r X t d f Y a o D}
set_option maxHeartbeats 1100000 in
theorem batch_gain {value : B → ℝ} (ha : Function.Injective a)
    (h : ∀ i, SharedLen v V U r X (t i) (d i) f Y a o P (D i) (value i))
    (hD : ∀ i, 1 ≤ (D i).lo ∧ (D i).hi ≤ v.resPrime.val)
    (hj : Pairwise fun i j => Disjoint (↑(D i) : Set ℝ) (D j)) :
    SharedBatch v V U r X D t d f Y a o P value := by
  unfold SharedLen at h
  choose N c hc hf hq using h
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  let w := max 0 (max C ((n:ℝ)/2*f.w))
  have hw : (n:ℝ)/2*f.w ≤ w := le_max_of_le_right (le_max_right ..)
  refine ⟨w,le_max_left ..,hw,?_⟩
  intro R
  obtain ⟨e,he⟩ := choose_scale v.resPrime r R
  let M (j : B × Whole m k × Branch E r) :=
    let i := j.1
    let y := j.2.1
    let z := j.2.2
    max (max (2*marks v r X (t i) (V y) z) (2*marks v r X (t i) (U y) z))
      (e*marks v r X (t i) (V y) z)
  let l := max (univ.sup (fun i => 2*N i)) (univ.sup M)
  refine ⟨l,?_⟩
  intro H top s inst hH hp hg ι u L b T I hr hb hd
  have hR : 0 ≤ R := by linarith only [hp.lo none,hp.hi none,hp.nn]
  let W : Band := ⟨1,v.resPrime.val,one_pos,prime_gt _⟩
  have hB (i) (_ : i ∈ univ) :=
    (mul_le_mul_of_nonneg_right (hD i).2 (hR.trans hH)).trans hb
  apply merge_gain v T I V r X (sources v (b:=b) a (Z)) univ D t univ
    (hotRows f Y) (panelDepth top R n f γ) s _ hd hR hH (sources_onto v ha)
    W (by change _ ≤ _ * (1:ℝ);rw [mul_one])
    (fun _ _ _ _ hne => hj hne) (fun i _ => Band.le_iff.mpr (hD i)) hB
    (fun i _ => hp.panel hw i)
  intro i hi
  have hM (j k) : M (i,j,k) ≤ l :=
    (Finset.le_sup (f:=M) (mem_univ _)).trans (le_max_right ..)
  exact hq i T I R H top s e l (NeZero.ne _) hr
    (((Finset.le_sup (f:=fun i => 2*N i) hi).trans (le_max_left ..)).trans hd)
    hH (hB i hi)
    (hp.mono (hc i) (le_max_of_le_right (le_max_of_le_left (hC (Set.mem_range_self i)))))
    (fun j k => ((le_max_of_le_left (le_max_left ..)).trans (hM j k)).trans hd)
    (fun j k => ((le_max_of_le_left (le_max_right ..)).trans (hM j k)).trans hd)
    (hg i) (fun j hj => (mul_le_mul_of_nonneg_right (hD i).2 hR).trans (he j hj))
    (fun j k => (le_max_right ..).trans (hM j k)) hd
end
end Erdos137.Price
#print axioms Erdos137.Price.batch_gain
