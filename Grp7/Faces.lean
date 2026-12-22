module

public import DictoHeptahedra.ZPhi

@[expose] public section

/-!
# Faces of a solid given by exact corners and face planes

For corners `P : Fin n → ZV` and face planes `A i · x ≤ B i`: `onCount` counts the corners on a plane; `isEdge` says two
corners lie together on at least two face planes; for a list `f` of corners (a face, in cyclic order) `cyc f k` is its
`k`-th side, `sideF` its squared length and `diagF` the squared length of the `k`-th short diagonal (corners `k`, `k + 2`).

With Claude (Anthropic).
-/

namespace Grp7.Faces

open DictoHeptahedraProof

def onCount {m n : ℕ} (A : Fin m → ZV) (B : Fin m → ZP) (P : Fin n → ZV) (i : Fin m) : ℕ :=
  ((List.finRange n).filter fun j => decide (zvDot (A i) (P j) = B i)).length

def isEdge {m n : ℕ} (A : Fin m → ZV) (B : Fin m → ZP) (P : Fin n → ZV) (j k : Fin n) : Bool :=
  decide (2 ≤ ((List.finRange m).filter fun i =>
    decide (zvDot (A i) (P j) = B i) && decide (zvDot (A i) (P k) = B i)).length)

def cyc {n : ℕ} [NeZero n] (f : List (Fin n)) (k : ℕ) : Fin n × Fin n := (f.getD k 0, f.getD ((k + 1) % f.length) 0)

def sideF {n : ℕ} [NeZero n] (P : Fin n → ZV) (f : List (Fin n)) (k : ℕ) : ZP :=
  zvDot (zvSub (P (cyc f k).1) (P (cyc f k).2)) (zvSub (P (cyc f k).1) (P (cyc f k).2))

def diagF {n : ℕ} [NeZero n] (P : Fin n → ZV) (f : List (Fin n)) (k : ℕ) : ZP :=
  zvDot (zvSub (P (f.getD k 0)) (P (f.getD ((k + 2) % f.length) 0)))
    (zvSub (P (f.getD k 0)) (P (f.getD ((k + 2) % f.length) 0)))

end Grp7.Faces
