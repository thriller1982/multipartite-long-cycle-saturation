import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q4_24 : qGoal base v4 e24 :=
  qIndexed_sound base (p:=[v4, v13, v15, v17, v14, v9, v10, v11, v12, v3, v2, v7, v5, v8, v6, v1, v0])
    (q:=[e26, e15, e17, e19, e20, e12, e13, e14, e25, e2, e10, e4, e7, e5, e9, e0]) (by decide)

theorem q4_25 : qGoal base v4 e25 :=
  qIndexed_sound base (p:=[v4, v13, v15, v17, v14, v16, v11, v10, v9, v0, v1, v6, v8, v5, v7, v2, v3])
    (q:=[e26, e15, e17, e19, e16, e22, e13, e12, e24, e0, e9, e5, e7, e4, e10, e2]) (by decide)

theorem q4_26 : qGoal base v4 e26 :=
  qIndexed_sound base (p:=[v4, v6, v8, v5, v7, v2, v1, v0, v9, v10, v11, v12, v17, v14, v16, v13])
    (q:=[e3, e5, e7, e4, e10, e1, e0, e24, e12, e13, e14, e23, e19, e16, e18]) (by decide)

theorem q5_0 : qGoal base v5 e0 :=
  qIndexed_sound base (p:=[v5, v0, v9, v10, v11, v12, v17, v14, v16, v13, v4, v7, v2, v3, v8, v6, v1])
    (q:=[e8, e24, e12, e13, e14, e23, e19, e16, e18, e26, e6, e10, e2, e11, e5, e9]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
