import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem q25_10 : qGoal base v25 e10 :=
  qIndexed_sound base (p:=[v25, v9, v13, v12, v15, v11, v26, v24, v27, v23, v19, v16, v17, v21, v20, v22, v18, v14, v10, v3, v8, v6, v4, v7, v5, v0, v1, v2])
    (q:=[e36, e12, e15, e17, e14, e37, e34, e35, e32, e26, e23, e21, e24, e27, e28, e25, e19, e13, e40, e11, e5, e3, e6, e4, e8, e0, e1]) (by decide)

theorem q25_11 : qGoal base v25 e11 :=
  qIndexed_sound base (p:=[v25, v24, v27, v23, v19, v15, v12, v13, v9, v0, v1, v2, v7, v5, v8, v6, v4, v11, v26, v22, v20, v21, v17, v16, v18, v14, v10, v3])
    (q:=[e33, e35, e32, e26, e20, e17, e15, e12, e39, e0, e1, e10, e4, e7, e5, e3, e41, e37, e31, e28, e27, e24, e21, e22, e19, e13, e40]) (by decide)

theorem q25_12 : qGoal base v25 e12 :=
  qIndexed_sound base (p:=[v25, v9, v0, v1, v2, v3, v8, v5, v7, v4, v11, v15, v19, v23, v20, v21, v17, v16, v18, v22, v26, v24, v27, v10, v14, v12, v13])
    (q:=[e36, e39, e0, e1, e2, e11, e7, e4, e6, e41, e14, e20, e26, e29, e27, e24, e21, e22, e25, e31, e34, e35, e38, e13, e16, e15]) (by decide)

theorem q25_13 : qGoal base v25 e13 :=
  qIndexed_sound base (p:=[v25, v9, v13, v12, v14, v18, v16, v17, v21, v20, v22, v26, v24, v27, v23, v19, v15, v11, v4, v6, v8, v5, v0, v1, v2, v3, v10])
    (q:=[e36, e12, e15, e16, e19, e22, e21, e24, e27, e28, e31, e34, e35, e32, e26, e20, e14, e41, e3, e5, e7, e8, e0, e1, e2, e40]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
