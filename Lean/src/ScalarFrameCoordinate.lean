import ScalarFrameState

namespace Erdos137.Scalar
open NumberField Matrix Finset Module LinearMap
open scoped Classical
noncomputable section
variable {E I : Type} [Field E] [Fintype I]

abbrev Live (q : I → ℕ) (m : ℕ) := {i // m ≤ q i}

def readLive (E : Type) [Field E] (q : I → ℕ) (m : ℕ) :
    active E q m ≃ₗ[E] (Live q m → E) where
  toFun x j := x.val j.val
  invFun y := ⟨fun i => if h : m ≤ q i then y ⟨i,h⟩ else 0,
    fun i hi => by simp [not_le.mpr hi]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    by_cases h : m ≤ q i
    · simp [h]
    · simp [h,x.property i (not_le.mp h)]
  right_inv y := by funext j; simp [j.property]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {q : I → ℕ} {m : ℕ}

def liftLive (P : Module.End E (active E q m)) :=
  transport (readLive E q m).symm P

def liveMatrix (P : Module.End E (active E q m)) :
    Matrix (Live q m) (Live q m) E :=
  LinearMap.toMatrix' (liftLive P)

theorem liveMatrix_sq (P : Module.End E (active E q m)) (hd : LinearMap.det P ^ 2 = 1) :
    (liveMatrix P).det ^ 2 = 1 := by
  rw [liveMatrix,LinearMap.det_toMatrix',liftLive,transport_det,hd]

theorem liveMatrix_act (P : Module.End E (active E q m)) (x : active E q m) :
    liveMatrix P *ᵥ readLive E q m x = readLive E q m (P x) := by
  rw [liveMatrix,LinearMap.toMatrix'_mulVec,liftLive,transport]
  simp

theorem liveMatrix_fee (P : Module.End E (active E q m)) (hd : LinearMap.det P ^ 2 = 1)
    (v : InfinitePlace E) :
    Real.log ‖(v.embedding.mapMatrix (liveMatrix P)).det‖ = 0 := by
  rw [← RingHom.map_det]
  have hx : ‖v.embedding (liveMatrix P).det‖ ^ 2 = 1 := by
    rw [← norm_pow,← map_pow,liveMatrix_sq P hd,map_one,norm_one]
  rw [show ‖v.embedding (liveMatrix P).det‖ = 1 by
    nlinarith [norm_nonneg (v.embedding (liveMatrix P).det)],Real.log_one]

end
end Erdos137.Scalar
