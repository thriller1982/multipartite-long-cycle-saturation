import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem q3_10 : qGoal base v3 e10 :=
  qIndexed_sound base (p:=[v3, v2, v1, v0, v9, v13, v12, v14, v10, v27, v24, v26, v22, v18, v16, v17, v21, v20, v23, v19, v15, v11, v4, v6, v8, v5, v7])
    (q:=[e2, e1, e0, e39, e12, e15, e16, e13, e38, e35, e34, e31, e25, e22, e21, e24, e27, e29, e26, e20, e14, e41, e3, e5, e7, e4]) (by decide)

theorem q3_11 : qGoal base v3 e11 :=
  qIndexed_sound base (p:=[v3, v10, v14, v12, v13, v9, v25, v24, v26, v22, v18, v16, v17, v21, v20, v23, v19, v15, v11, v4, v7, v2, v1, v0, v5, v8])
    (q:=[e40, e13, e16, e15, e12, e36, e33, e34, e31, e25, e22, e21, e24, e27, e29, e26, e20, e14, e41, e6, e10, e1, e0, e8, e7]) (by decide)

theorem q3_12 : qGoal base v3 e12 :=
  qIndexed_sound base (p:=[v3, v10, v14, v18, v16, v17, v13, v12, v15, v19, v23, v27, v24, v25, v21, v20, v22, v26, v11, v4, v6, v8, v5, v7, v2, v1, v0, v9])
    (q:=[e40, e13, e19, e22, e21, e18, e15, e17, e20, e26, e32, e35, e33, e30, e27, e28, e31, e37, e41, e3, e5, e7, e4, e10, e1, e0, e39]) (by decide)

theorem q3_13 : qGoal base v3 e13 :=
  qIndexed_sound base (p:=[v3, v10, v27, v24, v26, v22, v18, v16, v17, v21, v20, v23, v19, v15, v11, v4, v6, v8, v5, v7, v2, v1, v0, v9, v13, v12, v14])
    (q:=[e40, e38, e35, e34, e31, e25, e22, e21, e24, e27, e29, e26, e20, e14, e41, e3, e5, e7, e4, e10, e1, e0, e39, e12, e15, e16]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
