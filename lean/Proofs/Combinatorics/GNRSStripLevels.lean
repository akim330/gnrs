import Proofs.Combinatorics.GNRSStripFar
import Proofs.Combinatorics.GNRSStripCore
import Proofs.Combinatorics.GNRSCylinderHost

/-!
# Levels reserved for a two-wheel search

Take gates on wheel a, use the next c levels to reach the
active rim, and retain another q levels for the mesh. The
last cut at a+c+q+1 admits all these edges. The first radial
step precedes the root used by the strip argument.
-/

noncomputable section
namespace GNRS.Flat
open SimpleGraph Disc Set Strip

variable {V : Type*} [Fintype V] {G H P P' : SimpleGraph V}
    {Z K R J S D X Y : Set V} {D₀ : Column.Rotation P} {D₁ : Column.Rotation P'}
    {n d a c n' d' a' c' k r : ℕ} {U : Channel P n d} {T : Channel P' n' d'}
    {L L' : List V} {x y : V}


/-- Three oriented cuts on one original channel. -/
structure ThreeCuts (G : SimpleGraph V) (Z K R : Set V) (D₀ : Column.Rotation P)
    (U : Channel P n d) (a c q : ℕ) where
  nest : Nest G Z K R D₀ U
  pos : 1 ≤ a
  space : 9 ≤ c
  depth : a+c+q+1 ≤ d
  gate : Halo G Z K R D₀ (U.wheel a).rim
  active : Halo G Z K R D₀ (U.wheel (a+c)).rim
  test : Halo G Z K R D₀ (U.wheel (a+c+q+1)).rim
  low : Oriented U a gate
  mid : Oriented U (a+c) active
  high : Oriented U (a+c+q+1) test

theorem Nest.three {q : ℕ} (u : Nest G Z K R D₀ U)
    (ha : 1 ≤ a) (hc : 9 ≤ c) (hd : a+c+q+1 < d) :
    Nonempty (ThreeCuts G Z K R D₀ U a c q) := by
  obtain ⟨x,hx⟩ := u.orient a ha (by omega)
  obtain ⟨y,hy⟩ := u.orient (a+c) (by omega) (by omega)
  obtain ⟨z,hz⟩ := u.orient (a+c+q+1) (by omega) hd
  exact ⟨⟨u,ha,hc,hd.le,x,y,z,hx,hy,hz⟩⟩

namespace ThreeCuts

variable {q q' : ℕ} {f : Fin k → Fin n} {g : Fin k → Fin n'}
    (b : ThreeCuts G Z K R D₀ U a c q)
    (b' : ThreeCuts G Z J S D₁ T a' c' q')


/-- The search graph on a single collar. -/
def host := b.test.envelope b.active

theorem available : U.Available b.host a (c+q) :=
  b.high.available b.nest b.mid (by have := b.pos; omega) (by omega) b.depth b.pos (by omega)

include b in
lemma large : a < d := by have := b.depth; omega

lemma advance : b.gate.rest ≤ b.active.rest :=
  b.gate.includes b.active (b.mid.strict b.nest b.low b.pos (by have := b.space; omega)
    (by have := b.depth; omega))

lemma inside : b.gate.society ⊆ b.active.society := by
  intro x m
  exact b.active.society_iff.mpr (.inl (b.mid.earlier b.nest b.low b.pos
    (by have := b.space; omega) (by have := b.depth; omega) m))

lemma launch_space : U.band a 1 ⊆ b.active.society := by
  have le : 0 ≤ c := Nat.zero_le _
  have all := b.mid.band_society (by have := b.depth; omega) le
  rw [Nat.add_zero,Nat.sub_zero] at all
  apply Set.Subset.trans _ all
  have := b.space
  rintro x (⟨r,l,h,m⟩|⟨r,l,h,i,m⟩)
  · exact .inl ⟨r,l,by omega,m⟩
  exact .inr ⟨r,l,by omega,i,m⟩

theorem excludes (no : Depth.Surface.NoBiclique G Z k) :
    ¬ Problem.Minor (completeGraph (Fin (k+k))) b.host :=
  b.high.envelope_excludes b.nest b.mid (by have := b.pos; omega) (by omega) b.depth no

#print axioms host
#print axioms available
#print axioms large
#print axioms advance
#print axioms inside
#print axioms launch_space
#print axioms excludes
end ThreeCuts
#print axioms ThreeCuts
#print axioms Nest.three
end GNRS.Flat
