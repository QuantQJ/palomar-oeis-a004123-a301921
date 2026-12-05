module

import Challenge

/-! Prints, fully elaborated, the definitions and the types of the theorems of `Challenge.lean`.
Run: `lake env lean verification/PrintChallenge.lean`. The two printouts are compared in
`verification/README.md`. -/

set_option pp.all true
#print OeisA004123A301921.lam
#print OeisA004123A301921.IsA004123
#print OeisA004123A301921.cfQ
#print OeisA004123A301921.IsA301921
#check @OeisA004123A301921.general
#check @OeisA004123A301921.a004123_exists
#check @OeisA004123A301921.a004123_periodic
#check @OeisA004123A301921.a301921_exists
#check @OeisA004123A301921.a301921_periodic
