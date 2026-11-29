// The validator panel's chain data: this validator's vote account, its stake and the epoch, as mainnet's
// public RPC reports them, cached by the CDN so that many viewers cost one set of requests every 30 s.
// Only these accounts are ever asked about: it is not a general RPC proxy.
const RPC = 'https://api.mainnet-beta.solana.com';
const VOTE = 'Ht7wK9baFqZe1SPAkQZWbBzrJWuwQvMWjjSozko1Z48t';
const STAKE = '3oMBbp8SBE1iGW5aULKRjYohAMh9q8DRZnBLxcvmj2zT';

async function rpc(method, params) {
  const res = await fetch(RPC, {
    method: 'POST',
    headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({ jsonrpc: '2.0', id: 1, method, params }),
    signal: AbortSignal.timeout(8000),
  });
  const body = await res.json();
  if (body.error) throw new Error(body.error.message);
  return body.result;
}

module.exports = async (req, res) => {
  try {
    const [epoch, votes, vote, stake] = await Promise.all([
      rpc('getEpochInfo', [{ commitment: 'confirmed' }]),
      rpc('getVoteAccounts', [{ votePubkey: VOTE, keepUnstakedDelinquents: true }]),
      rpc('getAccountInfo', [VOTE, { encoding: 'jsonParsed' }]),
      rpc('getAccountInfo', [STAKE, { encoding: 'jsonParsed' }]),
    ]);
    const entry = (votes.current[0] || votes.delinquent[0]) || null;
    const delegation = stake && stake.value && stake.value.data.parsed.info.stake;
    res.setHeader('Cache-Control', 'public, s-maxage=30, stale-while-revalidate=120');
    res.status(200).json({
      epoch: epoch.epoch,
      slotIndex: epoch.slotIndex,
      slotsInEpoch: epoch.slotsInEpoch,
      slot: epoch.absoluteSlot,
      vote: VOTE,
      identity: entry ? entry.nodePubkey : null,
      commission: entry ? entry.commission : null,
      activeStake: entry ? entry.activatedStake : 0,
      voteBalance: vote && vote.value ? vote.value.lamports : 0,
      stake: STAKE,
      delegated: delegation ? Number(delegation.delegation.stake) : 0,
      activationEpoch: delegation ? Number(delegation.delegation.activationEpoch) : null,
    });
  } catch (err) {
    res.status(502).json({ error: 'mainnet did not answer' });
  }
};
