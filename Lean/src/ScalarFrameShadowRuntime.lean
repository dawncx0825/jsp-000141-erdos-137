import ScalarFrameShadowCircuit

namespace Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X P S : Type} [Field K] [NumberField K]
  {n : ℕ} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {e h : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
  {d : ℕ} {T U : Finset P} {J : Sector}

variable [Finite X] [Nonempty X] {A : Env X} {x : P → X → Vec K n}


def through (x : P → X → Vec K n) (V : Stage K A) :=
  fun l z => x l (V.proj z)

structure Runtime (A : Env X) (x : P → X → Vec K n) (e h : ℝ)
    (weight : P → ℝ) (I : P → Fin n → Sector) (d : ℕ) (T : Finset P) (J : Sector) where
  work : Stage K A
  out : work.Y → Vec K n
  typed : work.env.Typed J out
  ok : ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (W : World L.series)
    (y : W.Val (fun _ => work.Y)) {α : ℝ}, W.Sees ((work.aux.scale α).read L) y →
      ∀ i, Branch W e weight I (fun l r s w => x l (work.proj (y s w)) r) (α*h) d T J
        (fun s w => out (y s w) i)

def Runtime.leaf (ht : ∀ l i, A.Typed (I l i) (fun y => x l y i))
    (l : P) (hw : weight l = 1/(2:ℝ)^d) (hi : ∀ i, I l i = J) (M : Fin n → Vec K n) :
    Runtime A x e h weight I d {l} J where
  work := Stage.start K A
  out y i := lin (M i) (x l y)
  typed := by
    intro y z hyz
    have he : x l y = x l z := by
      funext i
      exact ht l i (by rw [hi]; exact hyz)
    simp only [he]
  ok := by
    intro v κ L W y α _ i
    refine linear (M i) (y:=fun s w => x l (y s w)) fun r => ?_
    rw [← hi r]
    exact .leaf l r hw

theorem through_typed (ht : ∀ l i, A.Typed (I l i) (fun y => x l y i))
    (V : Stage K A) : ∀ l i, V.env.Typed (I l i) (fun y => through x V l y i) :=
  fun l i => (ht l i).comp V.loc

variable [Finite S] (b : Module.Basis S ℤ (𝓞 K)) (f : X → Vec K n)

def radii := insert (1 : ℝ) (Set.range (fun t : X × Fin n × S =>
  |(b.equivFun (f t.1 t.2.1) t.2.2 : ℝ)|))

def radius := Real.log (sSup (radii b f))

omit [NumberField K] [Nonempty X] in
theorem bounded : BddAbove (radii b f) :=
  ((Set.finite_range _).insert 1).bddAbove

omit [NumberField K] [Nonempty X] in
theorem one_le_sup : 1 ≤ sSup (radii b f) :=
  le_csSup (bounded b f) (Set.mem_insert 1 _)

omit [NumberField K] [Nonempty X] in
theorem radius_nonneg : 0 ≤ radius b f :=
  Real.log_nonneg (one_le_sup b f)

omit [NumberField K] [Nonempty X] in
theorem fits (x : X) (i : Fin n) (j : S) :
    |(b.equivFun (f x i) j : ℝ)| ≤ Real.exp (radius b f) := by
  rw [radius,Real.exp_log (lt_of_lt_of_le zero_lt_one (one_le_sup b f))]
  exact le_csSup (bounded b f) (.inr ⟨(x,i,j),rfl⟩)

omit [NumberField K] [Nonempty X] in
theorem radius_le {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ x i j, |(b.equivFun (f x i) j : ℝ)| ≤ Real.exp R) : radius b f ≤ R := by
  refine (Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (one_le_sup b f))).mpr ?_
  refine csSup_le ⟨1,Set.mem_insert ..⟩ ?_
  rintro _ (rfl|⟨⟨x,i,j⟩,rfl⟩)
  · exact Real.one_le_exp_iff.mpr hR
  exact hf x i j

end
end Erdos137.Scalar.Frame.Cold.Shadow
