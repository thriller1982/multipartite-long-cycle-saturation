import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem q24_40 : qGoal base v24 e40 :=
  qIndexed_sound base (p:=[v24, v25, v9, v13, v12, v15, v19, v23, v27, v10, v14, v18, v16, v17, v21, v20, v22, v26, v11, v4, v6, v8, v5, v0, v1, v2, v3])
    (q:=[e33, e36, e12, e15, e17, e20, e26, e32, e38, e13, e19, e22, e21, e24, e27, e28, e31, e37, e41, e3, e5, e7, e8, e0, e1, e2]) (by decide)

theorem q24_41 : qGoal base v24 e41 :=
  qIndexed_sound base (p:=[v24, v25, v9, v13, v12, v14, v18, v16, v17, v21, v20, v22, v26, v11, v15, v19, v23, v27, v10, v3, v2, v1, v0, v5, v8, v6, v4])
    (q:=[e33, e36, e12, e15, e16, e19, e22, e21, e24, e27, e28, e31, e37, e14, e20, e26, e32, e38, e40, e2, e1, e0, e8, e7, e5, e3]) (by decide)

theorem q25_0 : qGoal base v25 e0 :=
  qIndexed_sound base (p:=[v25, v9, v13, v12, v14, v10, v27, v24, v26, v22, v18, v16, v17, v21, v20, v23, v19, v15, v11, v4, v6, v1, v2, v3, v8, v5, v0])
    (q:=[e36, e12, e15, e16, e13, e38, e35, e34, e31, e25, e22, e21, e24, e27, e29, e26, e20, e14, e41, e3, e9, e1, e2, e11, e7, e8]) (by decide)

theorem q25_1 : qGoal base v25 e1 :=
  qIndexed_sound base (p:=[v25, v9, v13, v12, v14, v10, v27, v24, v26, v22, v18, v16, v17, v21, v20, v23, v19, v15, v11, v4, v6, v8, v3, v2, v7, v5, v0, v1])
    (q:=[e36, e12, e15, e16, e13, e38, e35, e34, e31, e25, e22, e21, e24, e27, e29, e26, e20, e14, e41, e3, e5, e11, e2, e10, e4, e8, e0]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
