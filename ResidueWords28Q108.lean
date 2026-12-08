import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem q10_12 : qGoal base v10 e12 :=
  qIndexed_sound base (p:=[v10, v3, v2, v1, v0, v5, v8, v6, v4, v11, v15, v19, v16, v17, v13, v12, v14, v18, v22, v26, v24, v27, v23, v20, v21, v25, v9])
    (q:=[e40, e2, e1, e0, e8, e7, e5, e3, e41, e14, e20, e23, e21, e18, e15, e16, e19, e25, e31, e34, e35, e32, e29, e27, e30, e36]) (by decide)

theorem q10_13 : qGoal base v10 e13 :=
  qIndexed_sound base (p:=[v10, v3, v2, v1, v0, v5, v8, v6, v4, v11, v15, v19, v23, v20, v21, v17, v16, v18, v22, v26, v24, v25, v9, v13, v12, v14])
    (q:=[e40, e2, e1, e0, e8, e7, e5, e3, e41, e14, e20, e26, e29, e27, e24, e21, e22, e25, e31, e34, e33, e36, e12, e15, e16]) (by decide)

theorem q10_14 : qGoal base v10 e14 :=
  qIndexed_sound base (p:=[v10, v27, v23, v20, v21, v25, v24, v26, v22, v18, v14, v12, v15, v19, v16, v17, v13, v9, v0, v1, v2, v3, v8, v5, v7, v4, v11])
    (q:=[e38, e32, e29, e27, e30, e33, e34, e31, e25, e19, e16, e17, e20, e23, e21, e18, e12, e39, e0, e1, e2, e11, e7, e4, e6, e41]) (by decide)

theorem q10_15 : qGoal base v10 e15 :=
  qIndexed_sound base (p:=[v10, v3, v2, v1, v0, v5, v8, v6, v4, v11, v15, v19, v23, v27, v24, v26, v22, v20, v21, v25, v9, v13, v17, v16, v18, v14, v12])
    (q:=[e40, e2, e1, e0, e8, e7, e5, e3, e41, e14, e20, e26, e32, e35, e34, e31, e28, e27, e30, e36, e12, e18, e21, e22, e19, e16]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
