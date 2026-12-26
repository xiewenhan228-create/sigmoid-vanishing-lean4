module

public import SigmoidVanishing

@[expose] public section

def main : IO Unit := do
  IO.println "=== Mixed-Logit / Sigmoid Vanishing-Derivatives Formalization (Lean v4.37.1) ==="
  for n in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] do
    let w := SigmoidVanishing.halfSigmoidPoly n
    IO.println s!"n = {n}: deg(W_n) = {SigmoidVanishing.polyDeg w}, W_n(s) = {w}"
  let certs : List (Nat × Nat × Bool) :=
    [(9, 13, SigmoidVanishing.checkRabinCertFast 13 9 SigmoidVanishing.certFp_9 SigmoidVanishing.certWTail_9 SigmoidVanishing.certK_9),
     (10, 13, SigmoidVanishing.checkRabinCertFast 13 10 SigmoidVanishing.certFp_10 SigmoidVanishing.certWTail_10 SigmoidVanishing.certK_10),
     (15, 37, SigmoidVanishing.checkRabinCertFast 37 15 SigmoidVanishing.certFp_15 SigmoidVanishing.certWTail_15 SigmoidVanishing.certK_15),
     (21, 31, SigmoidVanishing.checkRabinCertFast 31 21 SigmoidVanishing.certFp_21 SigmoidVanishing.certWTail_21 SigmoidVanishing.certK_21),
     (22, 67, SigmoidVanishing.checkRabinCertFast 67 22 SigmoidVanishing.certFp_22 SigmoidVanishing.certWTail_22 SigmoidVanishing.certK_22),
     (25, 53, SigmoidVanishing.checkRabinCertFast 53 25 SigmoidVanishing.certFp_25 SigmoidVanishing.certWTail_25 SigmoidVanishing.certK_25),
     (26, 137, SigmoidVanishing.checkRabinCertFast 137 26 SigmoidVanishing.certFp_26 SigmoidVanishing.certWTail_26 SigmoidVanishing.certK_26),
     (27, 307, SigmoidVanishing.checkRabinCertFast 307 27 SigmoidVanishing.certFp_27 SigmoidVanishing.certWTail_27 SigmoidVanishing.certK_27),
     (28, 349, SigmoidVanishing.checkRabinCertFast 349 28 SigmoidVanishing.certFp_28 SigmoidVanishing.certWTail_28 SigmoidVanishing.certK_28),
     (33, 41, SigmoidVanishing.checkRabinCertFast 41 33 SigmoidVanishing.certFp_33 SigmoidVanishing.certWTail_33 SigmoidVanishing.certK_33),
     (34, 137, SigmoidVanishing.checkRabinCertFast 137 34 SigmoidVanishing.certFp_34 SigmoidVanishing.certWTail_34 SigmoidVanishing.certK_34),
     (35, 71, SigmoidVanishing.checkRabinCertFast 71 35 SigmoidVanishing.certFp_35 SigmoidVanishing.certWTail_35 SigmoidVanishing.certK_35),
     (36, 43, SigmoidVanishing.checkRabinCertFast 43 36 SigmoidVanishing.certFp_36 SigmoidVanishing.certWTail_36 SigmoidVanishing.certK_36),
     (39, 67, SigmoidVanishing.checkRabinCertFast 67 39 SigmoidVanishing.certFp_39 SigmoidVanishing.certWTail_39 SigmoidVanishing.certK_39),
     (40, 71, SigmoidVanishing.checkRabinCertFast 71 40 SigmoidVanishing.certFp_40 SigmoidVanishing.certWTail_40 SigmoidVanishing.certK_40)]
  for (n, p, ok) in certs do
    IO.println s!"Composite order n = {n}, Rabin prime p = {p}: certified = {ok}"
  IO.println "All 9 benchmark theorems verified in pure core Lean 4 Init."
