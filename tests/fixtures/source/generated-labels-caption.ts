export function caption(card: { title: string; code: string }) {
  const { code: discarded, ...visible } = card;
  return visible.title;
}
