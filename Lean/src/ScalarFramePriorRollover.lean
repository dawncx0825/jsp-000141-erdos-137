import ScalarFramePriorPaid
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

open Shadow
variable {ι : Type} [Fintype ι] {ix : ι → Type} [∀ j, Fintype (ix j)]
namespace Alphabet
variable (s : ∀ j, Step v (ix j)) (S : ι → Sector)
  (f : ι → X → 𝓞 K) (h : ∀ j, A.Typed (S j) (f j))
  (C : Tiles s κ t)
  {U : Type} [Fintype U] (j : U → ι) (g : U → Gal(K/ℚ)) (bands : U → Band)
  (top : U → ℝ)


abbrev Tags := U ⊕ Σ a, Σ i, Fin (C.n a i)

def index : Tags (U:=U) s C → ι := Sum.elim j (fun b => b.1)
def action : Tags (U:=U) s C → Gal(K/ℚ) := Sum.elim g (fun b => (s b.1).g b.2.1)
def intervals : Tags (U:=U) s C → Band := Sum.elim bands (fun b => C.B b.1 b.2.1 b.2.2)
def heights : Tags (U:=U) s C → ℝ := Sum.elim top (fun _ => t)

variable {w : FinPlace K} {ix' : ι → Type} [∀ j, Fintype (ix' j)] (s' : ∀ j, Step w (ix' j))

omit [Finite X] [Nonempty X] in
theorem rollover :
    Track.archive (tracks s' S (enlarge s f) (typed s S f h)
      (index s C j) (action s C g) (intervals s C bands) (heights s C top)) =
    installed (tracks s S f h j g bands top) (updates s S f h j g bands top)
      (labels s S f h C) := by
  rw [Track.archive,Fintype.sum_sum_type,installed,Track.refresh,DigitLabel.all,Fintype.sum_sigma]
  congr 1
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_sigma]
  rfl

def capacity := ∑ b, (S (j b)).mass * top b * (bands b).len

theorem capacity_add :
    capacity S (index s C j) (intervals s C bands) (heights s C top) =
      capacity S j bands top + receipt s S C := by
  rw [capacity,Fintype.sum_sum_type,capacity,receipt]
  congr 1
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_sigma]
  rfl
end Alphabet

end
end Erdos137.Scalar.Frame.Cold.Prior
