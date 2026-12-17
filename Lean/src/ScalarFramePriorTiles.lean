import ScalarFramePriorAlphabet
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

open Real Profile
variable {W : World L.series} {z : W.Val (fun _ => X)} {J : Sector}
  {x a : X → 𝓞 K} {D : Band} {t : ℝ}

variable {ι : Type} [Fintype ι] {ix : ι → Type} [∀ j, Fintype (ix j)]
namespace Alphabet
variable (s : ∀ j, Step v (ix j)) (S : ι → Sector)
  (f : ι → X → 𝓞 K) (h : ∀ j, A.Typed (S j) (f j))

def enlarge (j : ι) (z : X × Letters s) := (s j).put (f j z.1) (z.2 j)

omit [Finite X] [Nonempty X] in
include h in
theorem typed (j : ι) : (A.prod (alphabet s S)).Typed (S j) (enlarge s f j) :=
  fun _ _ hz => congrArg₂ (s j).put (h j hz.1) (hz.2 j le_rfl)

def conjugate (j : ι) (σ : Gal(K/ℚ)) (D : Band) (u : ℝ) : Track K A where
  sector := S j
  x := fun z => σ • f j z
  typed := (h j).post _
  band := D
  height := u
  mult := σ • (s j).factor
  ne := fun hσ => (s j).factor_ne ((MulAction.injective σ) (hσ.trans (smul_zero σ).symm))

def extend (j : ι) (σ : Gal(K/ℚ)) (D : Band) (u : ℝ) :
    (conjugate s S f h j σ D u).Extension (alphabet s S) where
  y := fun z => σ • enlarge s f j z
  typed := (typed s S f h j).post _
  patch := fun z => σ • (s j).lift (z j)
  change := by
    intro z
    change σ • ((s j).factor * f j z.1 + (s j).lift (z.2 j)) -
        (σ • (s j).factor) * (σ • f j z.1) = _
    rw [smul_add,smul_mul',add_sub_cancel_left]

structure Tiles (s : ∀ j, Step v (ix j)) (κ t : ℝ) where
  e : v.e = 1
  f : v.f = 1
  n : (j : ι) → ix j → ℕ
  B : (j : ι) → (i : ix j) → Fin (n j i) → Band
  cover : ∀ j i r, 0 < r → ∃ (b : Fin (n j i)) (m : ℤ), (v.resPrime.val : ℝ)^m * r ∈ B j i b
  low : ∀ j i b, t * (B j i b).hi ≤ κ * log v.resPrime.val

variable (C : Tiles s κ t)

def label (j : ι) (i : ix j) : DigitLabel v κ t (A.prod (alphabet s S)) :=
  DigitLabel.atSplit C.e C.f ((typed s S f h j).post (fun y => (s j).g i • y))
    (C.B j i) (C.cover j i) (C.low j i)

def labels (b : Σ j, ix j) : DigitLabel v κ t (A.prod (alphabet s S)) :=
  label s S f h C b.1 b.2

omit [Finite X] [Nonempty X] in
theorem separate (w z : X × Letters s)
    (he : ∀ b, (labels s S f h C b).value w = (labels s S f h C b).value z) :
    w.2 = z.2 := by
  funext j
  refine (s j).separate (f j w.1) (f j z.1) _ _ fun i => ?_
  exact (DigitLabel.split_value C.e C.f
    ((typed s S f h j).post (fun y => (s j).g i • y))
    (C.B j i) (C.cover j i) (C.low j i) w z).mp (he ⟨j,i⟩)

theorem digits [IsGalois ℚ K] [Profiles] (lower : Lower K) (hk : 0 < κ)
    (hu : v.abv (discr K) = 1) (ht : 0 ≤ t) {u : W.Val (fun _ => X × Letters s)}
    (hs : W.Sees ((DigitLabel.all (labels s S f h C)).read L) u) :
    W.At (up t) (fun i w => (u i w).2) :=
  DigitLabel.decode _ lower hk hu ht (separate s S f h C) hs

end Alphabet

end
end Erdos137.Scalar.Frame.Cold.Prior
