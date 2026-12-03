//! R2 双尾针 D4 入口。每条掩码只覆盖已登记的归一化列字。

use super::_specialized_tail::Shape;

const DOUBLE_CUBES: [(u64, u64); 48] = [
    (0x403403681a, 0xffffff7f7f),
    (0x403403a81a, 0xffffffbf7f),
    (0x46b403681a, 0xf7ffff7f7f),
    (0x46b403a81a, 0xf7ffffbf7f),
    (0x4ab403681a, 0xfbffff7f7f),
    (0x4ab403a81a, 0xfbffffbf7f),
    (0x76b1a4001a, 0xf7ffffff7f),
    (0x76b1a4681a, 0xf7ffff7f7f),
    (0x76b1a4a81a, 0xf7ffffbf7f),
    (0x76b404001a, 0xf7ffffff7f),
    (0x76b404681a, 0xf7ffff7f7f),
    (0x76b404a81a, 0xf7ffffbf7f),
    (0x7ab1a4001a, 0xfbffffff7f),
    (0x7ab1a4681a, 0xfbffff7f7f),
    (0x7ab1a4a81a, 0xfbffffbf7f),
    (0x7ab404001a, 0xfbffffff7f),
    (0x7ab404681a, 0xfbffff7f7f),
    (0x7ab404a81a, 0xfbffffbf7f),
    (0xb6b404001a, 0xf7ffffff7f),
    (0xb6b404681a, 0xf7ffff7f7f),
    (0xb6b404a81a, 0xf7ffffbf7f),
    (0xbab404001a, 0xfbffffff7f),
    (0xbab404681a, 0xfbffff7f7f),
    (0xbab404a81a, 0xfbffffbf7f),
    (0xc69daa6900, 0xfffdffffff),
    (0xc69daa691a, 0xfffdffffdf),
    (0xc69daa692a, 0xfffdffffef),
    (0xc69eaa6900, 0xfffeffffff),
    (0xc69eaa691a, 0xfffeffffdf),
    (0xc69eaa692a, 0xfffeffffef),
    (0xd0100a68da, 0xffffffffdf),
    (0xd0100a68ea, 0xffffffffef),
    (0xd011aa68da, 0xfffdffffdf),
    (0xd011aa68ea, 0xfffdffffef),
    (0xd012aa68da, 0xfffeffffdf),
    (0xd012aa68ea, 0xfffeffffef),
    (0xd01daa6900, 0xfffdffffff),
    (0xd01daa691a, 0xfffdffffdf),
    (0xd01daa692a, 0xfffdffffef),
    (0xd01eaa6900, 0xfffeffffff),
    (0xd01eaa691a, 0xfffeffffdf),
    (0xd01eaa692a, 0xfffeffffef),
    (0xd02daa6900, 0xfffdffffff),
    (0xd02daa691a, 0xfffdffffdf),
    (0xd02daa692a, 0xfffdffffef),
    (0xd02eaa6900, 0xfffeffffff),
    (0xd02eaa691a, 0xfffeffffdf),
    (0xd02eaa692a, 0xfffeffffef),
];

pub(super) fn is_double(words: Shape) -> bool {
    let mut mirror = words;
    mirror.reverse();
    let canonical: Shape = [words, mirror]
        .into_iter()
        .flat_map(|columns| {
            (0..4).map(move |turn| std::array::from_fn(|q| columns[(q + turn) % 4]))
        })
        .min()
        .unwrap();
    let packed = (0..4).fold(0u64, |code, q| code | (u64::from(canonical[q]) << (10 * q)));
    DOUBLE_CUBES
        .iter()
        .any(|&(bits, mask)| packed & mask == bits)
}
